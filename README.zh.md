# 大理推理机（Dali Reasoner）

**用 Lean 4 写成的 OWL 描述逻辑推理机：每个“是”或“否”的答案，都带证明或经过检查的反模型。**

[English README](README.md) · [Deutsch](README.de.md) · [教程](docs/tutorial.zh.md) ·
[推理机优化课程](https://dali.baojie.dev/zh/)

> 状态：预发布，v0.64.1。支持 OWL 2 DL（SROIQ(D) 加 keys），五种 OWL 2 语法均可读取。
> 不支持 owl:topDataProperty 和 owl:real 上的 facet。由内部原型迁入，历史保留。

## 为什么叫“大理”

大理寺是古代中国复核案件的最高机关：它审查证据，作出终审裁定。“理”字又是“推理”的理。
推理机该做的正是这件事：权衡公理，给出一个可以复核的结论。Dali 的答案同理：
给不出证明或反模型，就不作数。

（英文名 Dali 的缩写是另一种读法，见英文 README 的 “Why Dali”。）

## 它与别的推理机有什么不同

多数 OWL 推理机要你相信它的实现。大理只要求你相信 Lean 的内核、定理的陈述，以及把你的文件
翻译成知识库的读取器：

- **“不可满足”/“包含关系成立”**：附带经内核检查的证明，在满足知识库的**所有**解释中都成立。
- **“可满足”/“包含关系不成立”**：附带一个有限反模型，内核检查它满足知识库的**每一条**公理。

推理机本身仍可能有缺陷，但错误的答案带不出这样的凭证。预算内判不出时，它回答 *unknown*，不猜。
终止性和完备性没有证明，所以有时会回答 *unknown*；可靠性（证明和反模型都正确）是有保证的。

只用 Lean 核心：不用 Mathlib，没有 `sorry`，不用 `native_decide`，`#print axioms` 只显示
Lean 的三条标准公理。

## 快速开始

需要 [elan](https://github.com/leanprover/elan)（它按 `lean-toolchain` 安装 Lean）和 Python 3.10 以上，
没有其他依赖。

```
git clone https://github.com/baojie/dali && cd dali
scripts/tour.py               # 终端里的导览，会问用英文还是中文
```

第一次运行要编译，需要几分钟。导览共十课，从“Tom 是一只猫”讲到矛盾、开放世界推理、传递和逆角色、
计数、nominal、角色链、数据值，直到推理机判不出的问题。同样的文字和答案在
[docs/tutorial.zh.md](docs/tutorial.zh.md)。

## 问自己的问题

用 Manchester 语法写本体（[`examples/tour/`](examples/tour) 里的文件可作模板）：

```
scripts/dali.py check    FILE                          # 一致吗？
scripts/dali.py classify FILE                          # 类层次、不可满足的类
scripts/dali.py sat      FILE "Bird and not Flyer"     # 这个类可以有成员吗？
scripts/dali.py sub      FILE Penguin Animal           # 每只 Penguin 都是 Animal 吗？
scripts/dali.py type     FILE Carol "hasAncestor some Noble"   # Carol 是吗？
```

`--lang zh` 用中文回答，`--timeout` 设时限（秒，默认 60）。

## 速度

同样的 14 个 ORE 2015 本体（8 个 EL，6 个 DL），同一台机器和工具链，用每个发布标签编出的程序，
用户 CPU 秒数，每个本体限 150 秒。所有跑完的结果在各版本中答案一致。

| 版本 | 0.17 | 0.20 | 0.24 | 0.28 | 0.29 | 0.30 | 0.34 | 0.37 | 0.38 | 0.43 | 0.45 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 14 个本体合计（秒） | 1908+ | 1274+ | 1040+ | 668 | 372 | 239 | 145 | 130 | 92 | 86 | 70 |
| 150 秒内未完成的本体数 | 12 | 7 | 4 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |

“+”表示下界：未完成的按 150 秒计。v0.45.0 比 v0.17.0 至少快 27 倍，比 v0.28.0 快 9.5 倍。
方法、各版本数据和没有奏效的实验见英文文档 [speed by version](docs/2026-12-26-version-speedup.md)。

v0.62.0 加入混合分类。EL 证书证明包含关系。用部分公理构造的模型经整个术语盒检查后，
可以排除许多候选包含关系。余下的交给表算法。

v0.63.0 构造模型时，同一节点上对同一函数角色的两个存在限制可以共用一个后继。
分类前仍须用整个术语盒检查候选图。

v0.64.0 增加一条经证明的规则，把存在限制和全称限制合起来。
构造模型时，可单独给某个来源的后继增加标签，保留其他来源的原有后继。

v0.64.1 刷新阻塞状态时，逐节点计算新状态，避免反复复制已有的状态数组。

| 版本 | 分类改动 |
|---|---|
| 0.61 | 按实测代价调整测试组大小 |
| 0.62 | 混合分类，复用经检查的模型 |
| 0.63 | 为函数角色合并同源后继 |
| 0.64 | 证书与候选模型中的全称限制 |

完整的测试集结果、文件布局、表达力表和路线图见[英文 README](README.md)。

## 课程

[《本体推理机优化技术》](https://dali.baojie.dev/zh/)：19 讲，有讲义和幻灯片，可在线阅读或下载 PDF，
从 Lean 入门和描述逻辑讲到推理机的工程实现，以 Dali 为贯穿的例子。LaTeX 源码在 `course/`（CC BY 4.0）。

## 作者与许可

大理推理机由 [Jie Bao（鲍捷）](https://github.com/baojie) 与编码 agent 一起开发。
许可证：[Apache License 2.0](LICENSE)。
