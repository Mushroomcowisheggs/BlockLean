# BlockLean —— Lean 4 块级方言工具集

> English version: [README.md](README.md)

把 Lean 4 的布局敏感语法（缩进承载结构）改写为显式 `{ }` 块 + 分号风格。
三件工具：

| 工具 | 文件 | 作用 |
|---|---|---|
| **对接器** | [Block.lean](Block.lean) | 可复用模块：`import Block` 后可直接手写块级方言 |
| **一键规范器** | [blocknorm.lean](blocknorm.lean) | 把标准布局风格的 `.lean` 文件自动转换为块级方言 |
| **格式化器** | [blockfmt.lean](blockfmt.lean) | 按 4 空格 K&R / 1TBS 风格重排块级方言的换行、空格与缩进 |

环境：Lean 4.36.0（其他版本未实测）。

方言**无关键字后缀**：`match e with { ... }` 等写法与原生写法自动共存——
解析器按最长匹配派发，带 `{ }` 块的形式吃得更长自动胜出，原生形式自动回退。

## 对接器用法

```sh
lean -o Block.olean Block.lean      # 一次性编译出 .olean
lean 你的文件.lean                   # 需让 LEAN_PATH 指向本目录（含 Block.olean）
```

之后在文件里 `import Block`，即可使用：

| 方言语法 | 替代的布局敏感写法 |
|---|---|
| `module { c1; c2; ... };` | 顶层命令序列（亦兼容裸 `{ ... }`） |
| `namespace N { ... }` / `section N { ... }` | `namespace ... end` |
| `mutual { ... }` | `mutual ... end` |
| `match e with { p => e; ... }` | `match ... with \| ...` |
| `fun { p => e; ... }` | `fun \| ...` |
| `by { t1; t2; ... }` | `by` 策略块 |
| `{ x := v; y := w; }` | 结构体实例值 `{ x := v, y := w }`（逗号） |
| `structure S where { x : T; ...; }` | `structure` 字段 |
| `{ let x := e; ...; body; }` | `let` / `have` 局部绑定块 |

原生即免布局、直接使用：`do { ...; ... }`、`let x := e; ...`、
`if c then { ... } else { ... }`、`for ... do { ... }`、inductive 的 `|` 分支。

要点：

- 所有方言语法都基于 `sepBy` 分隔符解析或宏展开建树，**与缩进完全无关**；
- `do { }` 项之间**必须写 `;`**（否则相邻项会被拼成应用表达式）；
- 原生 `by { }` 与结构体字面量 `{ }` 内部仍有列检查（元素列 ≥ 首元素列）——
  方言的 `;` 形式无列检查，原生形式解析失败时自动由方言接管；
- 原生写法原样保留：`fun { x } => ...`（隐式绑定器）、
  `structure S where { x : Nat }`（隐式字段）、`{ x := 1, y := 2 }`（逗号字面量）
  语义均不受影响；
- **单字段结构体的块必须以 `;` 结尾**（`structure S where { x : Nat; }`），
  否则 `{ x : Nat }` 会按原生的隐式字段解析（这是有意保留的原生语义）；
- `match e with { ... }` 的判别式须为普通项（方言形式不支持 `match h : e with`）。

手写示例见 [examples/dialect_demo.lean](examples/dialect_demo.lean)（全文件缩进
随意、注释任意穿插，7 项 `#eval` 全部正确）。

## 一键规范器用法

```sh
lean --run blocknorm.lean <输入.lean> [输出.lean]
# 省略输出路径时写入 <输入>.block.lean
```

## 格式化器用法

```sh
lean --run blockfmt.lean <输入.lean> [输出.lean]
# 省略输出路径时打印到标准输出
```

重排顶层 `module { ... };`（及旧版 `{ ... }`）块的换行、空格与缩进：4 空格缩进、
K&R / 1TBS 块风格（`{` 不换行、`} else {` 同行）、行尾分号、短结构体字面量与
`by { rfl }` 单行保持、块内空白行保留当前级缩进空格，同时原样保留头部 `import` /
方言外壳与全部注释。

算法：整文件解析成语法树 → **插入式文本改写**（只在记号边界插入 `{ }`/`;`、
替换 `where`/`|`/`end` 等少数关键字记号）→ 原文与注释逐字节保留。
不移动任何记号的列位置，显式分隔符只会放松解析约束，因此转换**保语义**。

转换表：

* 顶层命令序列 → `{ c1; c2; ... }`
* `namespace N ... end` → `namespace N { ... }`（`section` 同理）
* `mutual ... end` → `mutual { ... }`
* `do` 布局块 → 原生 `do { ...; ... }`
* `by` 策略块 → `by { ...; ... }`
* `match`/`fun` 分支 → `match e with { ... }` / `fun { ... }`
* `where` 结构实例 → `:= { x := v; ... }`
* `structure` 字段 → `structure S where { x : T; ...; }`
* 方程定义 `def f : T | p => e` → `def f : T := fun { p => e }`
* `let`/`have` 布局链 → 分号形式

输出文件自包含（方言外壳内联在文件头，只需 `import Lean`），可直接
`lean 输出.lean` 编译。

无法安全转换的构造只发警告并保持原样（仍布局敏感）：letRec/`where` 子句、
computedField、带 `extends`/`deriving`/默认值的 structure、含或模式的分支、
`match h : e` 带名判别式。文件自带的 import（含第三方库记号）按头部
imports 建解析环境，正常支持。

## 验证记录

* [examples/standard_demo.lean](examples/standard_demo.lean)（标准布局风格）
  经规范器转换后编译零错误，追加 8 项 `#eval` 与原文件输出逐字节一致；
* 方言与原生写法共存：原生 `match`/`fun`/`by`/逗号字面量/`where`/隐式绑定器/
  隐式字段全部实测语义不变；
* 免布局性质经编译器探针实测（错列缩进、行首分号、注释穿插均通过）。
