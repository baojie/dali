# Dali Reasoner 上手导览

[English](tutorial.md)

推理机读入一组事实和定义（本体），告诉你能从中推出什么。Dali 还告诉你为什么：说“是”时有覆盖所有模型的证明，说“否”时给一个具体的反例模型。每一课让语言多会说一件事。

文件用的是 OWL Manchester 语法：`SubClassOf` 是“是一种”，`EquivalentTo` 是定义一个类，`some` 是“至少有一个”，`only` 是“如果有，就全都是”。

```
scripts/tour.py --lang zh
```

本页由 `scripts/tour.py --markdown` 生成；请改 `scripts/tour_lessons.py`，不要改本页。

## 1. Hello, world (class hierarchy)

三个类、一个个体：猫是动物，Tom 是猫。

[`examples/tour/01-hello.omn`](../examples/tour/01-hello.omn)

```
Class: Animal
Class: Dog
Class: Cat
    SubClassOf: Animal

Individual: Tom
    Types: Cat
```

**Tom 是动物吗？**

```
$ scripts/dali.py type examples/tour/01-hello.omn Tom Animal
  是  已证明：在本体的每一个模型里都成立
```

没有人写过“Tom 是动物”。它是推出来的，这就是推理。

**Tom 是狗吗？**

```
$ scripts/dali.py type examples/tour/01-hello.omn Tom Dog
  否  下面是反例模型：它满足全部公理，但结论在 x0 处不成立
  ── 模型 ────────────────────────────────────────
  x0 (Tom)  Cat, Animal
```

“否”的意思是“推不出来”，而不是“Tom 肯定不是狗”：没有公理禁止一只猫同时是狗。模型给出的是一个遵守全部公理、而 Tom 不是狗的世界。

*动手试试* — 在 `Class: Dog` 下加一行 `DisjointWith: Cat`，再问 `sat 文件 "Cat and Dog"`。

## 2. 发现矛盾 (ALC: and, or, not)

鸟是会飞的动物；企鹅是不会飞的鸟。这里面有问题。

[`examples/tour/02-logic.omn`](../examples/tour/02-logic.omn)

```
Class: Animal
Class: Flyer
Class: Bird
    SubClassOf: Animal and Flyer
Class: Penguin
    SubClassOf: Bird and not Flyer
```

**类的层次结构是什么？**

```
$ scripts/dali.py classify examples/tour/02-logic.omn
  Bird ⊑ Animal
  Bird ⊑ Flyer
  Penguin: 不可满足（永远不可能有成员）
```

Penguin 不可满足：按这些定义，一只企鹅都不可能存在。找出这类建模错误是推理机的主要用途之一。

**能有鸟吗？**

```
$ scripts/dali.py sat examples/tour/02-logic.omn Bird
  是  下面是一个实例模型，已逐条公理核对过
  ── 模型 ────────────────────────────────────────
  x0      （不属于任何类）
  x1 (?)  Bird, Animal, Flyer
```

能，这就是一只（标 ? 的 x1）。对鸟来说本体没问题，出问题的只有企鹅。

*动手试试* — 把 `Bird and not Flyer` 改成 `Bird`，再做一次 classify。

## 3. 关系，以及你不知道的事 (ALC: some, only)

现在事物之间有关系了。`some` 要求至少有一个这样的关系，`only` 限制所有的。Alice 有个孩子 Bob，Bob 是医生。

[`examples/tour/03-exists-forall.omn`](../examples/tour/03-exists-forall.omn)

```
ObjectProperty: hasChild

Class: Person
Class: Doctor
Class: Parent
    EquivalentTo: Person and hasChild some Person
Class: DoctorParent
    EquivalentTo: Person and hasChild some (Person and Doctor)
Class: ProudParent
    EquivalentTo: Person and hasChild some Person and hasChild only Doctor

Individual: Alice
    Types: Person
    Facts: hasChild Bob
Individual: Bob
    Types: Person, Doctor
```

**Alice 是“有医生孩子的家长”吗？**

```
$ scripts/dali.py type examples/tour/03-exists-forall.omn Alice DoctorParent
  是  已证明：在本体的每一个模型里都成立
```

是：`some` 有 Bob 一个就够了。

**Alice 的孩子全是医生吗（ProudParent）？**

```
$ scripts/dali.py type examples/tour/03-exists-forall.omn Alice ProudParent
  否  下面是反例模型：它满足全部公理，但结论在 x0 处不成立
  ── 模型 ────────────────────────────────────────
  x0 (Alice)  Person, DoctorParent, Parent    hasChild → x2  hasChild → x1
  x1 (Bob)    Doctor, Person
  x2          （不属于任何类）
```

我们知道一个孩子，但不知道有没有别的。模型里 Alice 还有第二个孩子（x2），不是医生。这叫开放世界假设：没说的事并不等于假。

**每个“有医生孩子的家长”都是家长吗？**

```
$ scripts/dali.py sub examples/tour/03-exists-forall.omn DoctorParent Parent
  是  已证明：在本体的每一个模型里都成立
```

是。`sub` 问的是类而不是个体：有没有 Alice 和 Bob，答案都成立。

*动手试试* — 给 Alice 改成 `Types: Person, hasChild max 1 owl:Thing`，再问一次。

## 4. 祖先 (SH: transitive roles, role hierarchy)

父母是祖先，祖先的祖先还是祖先。Carol 的父母是 Dan，Dan 的父母是 Eve，Eve 是贵族。

[`examples/tour/04-transitive.omn`](../examples/tour/04-transitive.omn)

```
ObjectProperty: hasAncestor
    Characteristics: Transitive
ObjectProperty: hasParent
    SubPropertyOf: hasAncestor

Class: Noble

Individual: Carol
    Facts: hasParent Dan
Individual: Dan
    Facts: hasParent Eve
Individual: Eve
    Types: Noble
```

**Carol 有贵族祖先吗？**

```
$ scripts/dali.py type examples/tour/04-transitive.omn Carol 'hasAncestor some Noble'
  是  已证明：在本体的每一个模型里都成立
```

两条规则合起来：hasParent 是 hasAncestor 的子关系，hasAncestor 又是传递的。注意问题里的类是现场写的，本体里并没有。

**Carol 的父母里有贵族吗？**

```
$ scripts/dali.py type examples/tour/04-transitive.omn Carol 'hasParent some Noble'
  否  下面是反例模型：它满足全部公理，但结论在 x0 处不成立
  ── 模型 ────────────────────────────────────────
  x0 (Carol)  （不属于任何类）    hasParent → x2  hasAncestor → x1
  x1 (Eve)    Noble
  x2 (Dan)    （不属于任何类）    hasParent → x1
```

祖先不等于父母。模型里只有 Eve 是贵族。

*动手试试* — 删掉 `Characteristics: Transitive`，再问第一个问题。

## 5. 把关系反过来读 (I: inverse roles)

hasParent 是 hasChild 的逆关系。本体里只从 Alice 这一侧写了事实。

[`examples/tour/05-inverse.omn`](../examples/tour/05-inverse.omn)

```
ObjectProperty: hasChild
ObjectProperty: hasParent
    InverseOf: hasChild

Class: Doctor
Class: DoctorsChild
    EquivalentTo: hasParent some Doctor

Individual: Alice
    Types: Doctor
    Facts: hasChild Bob
Individual: Bob
```

**Bob 是医生的孩子吗？**

```
$ scripts/dali.py type examples/tour/05-inverse.omn Bob DoctorsChild
  是  已证明：在本体的每一个模型里都成立
```

“Alice hasChild Bob”同时就是“Bob hasParent Alice”。

*动手试试* — 删掉 `InverseOf` 那一行再问：你会看到一个反例模型。

## 6. 数数 (Q, F: counting)

每个人最多一个父亲（`Functional`）。而 Fay 名下写了 Ed 和 Frank 两个父亲。

[`examples/tour/06-counting.omn`](../examples/tour/06-counting.omn)

```
ObjectProperty: hasFather
    Characteristics: Functional
ObjectProperty: hasWheel

Class: Bicycle
    EquivalentTo: hasWheel exactly 2 owl:Thing
Class: Tricycle
    EquivalentTo: hasWheel exactly 3 owl:Thing

Individual: Fay
    Facts: hasFather Ed, hasFather Frank
Individual: Ed
Individual: Frank
```

**Ed 和 Frank 是同一个人吗？**

```
$ scripts/dali.py type examples/tour/06-counting.omn Ed '{Frank}'
  是  已证明：在本体的每一个模型里都成立
```

数据库会报错。推理机则推出两个名字指的是同一个人，因为没有任何公理说他们不同。

**一个东西能既是两轮车又是三轮车吗？**

```
$ scripts/dali.py sat examples/tour/06-counting.omn 'Bicycle and Tricycle'
  否  已证明：不存在任何模型
```

不能：它得恰好有 2 个又恰好有 3 个轮子。

*动手试试* — 在文件末尾加 `DifferentIndividuals: Ed, Frank`，再运行 `check`。

## 7. 封闭的清单 (O: nominals)

颜色只有红、黄、绿，没有别的。红绿灯只显示颜色；坏掉的灯至少显示四样东西。

[`examples/tour/07-nominals.omn`](../examples/tour/07-nominals.omn)

```
ObjectProperty: shows

Individual: Red
Individual: Amber
Individual: Green
DifferentIndividuals: Red, Amber, Green

Class: Color
    EquivalentTo: {Red, Amber, Green}
Class: TrafficLight
    SubClassOf: shows only Color
Class: BrokenLight
    SubClassOf: TrafficLight and shows min 4 owl:Thing
```

**坏灯可能存在吗？**

```
$ scripts/dali.py sat examples/tour/07-nominals.omn BrokenLight
  否  已证明：不存在任何模型
```

需要四种颜色，而世上只有三种。`{Red, Amber, Green}` 把清单封死了。

**红绿灯可能存在吗？**

```
$ scripts/dali.py sat examples/tour/07-nominals.omn TrafficLight
  是  下面是一个实例模型，已逐条公理核对过
  ── 模型 ────────────────────────────────────────
  x0          （不属于任何类）
  x1 (Red)    Color
  x2 (Amber)  Color
  x3 (Green)  Color
  x4 (?)      TrafficLight
```

可能。注意模型里的灯什么都没显示：`only` 并不要求一定有。

*动手试试* — 把 `min 4` 改成 `min 3`，再问一次 BrokenLight。

## 8. 关系的复合 (R: role chains (SROIQ))

父母的兄弟是舅舅/叔叔：`hasParent o hasBrother` 推出 hasUncle。

[`examples/tour/08-chains.omn`](../examples/tour/08-chains.omn)

```
ObjectProperty: hasParent
ObjectProperty: hasBrother
ObjectProperty: hasUncle
    SubPropertyChain: hasParent o hasBrother

Individual: Gil
    Facts: hasParent Hana
Individual: Hana
    Facts: hasBrother Ivan
Individual: Ivan
```

**Ivan 是 Gil 的叔伯吗？**

```
$ scripts/dali.py type examples/tour/08-chains.omn Gil 'hasUncle value Ivan'
  是  已证明：在本体的每一个模型里都成立
```

这是从 OWL 1 到 OWL 2 DL 的一步：用路径构造出新关系。

*动手试试* — 反过来问：`type 文件 Ivan "hasUncle value Gil"`。

## 9. 数值 ((D): data values)

关系也可以指向数据。18 岁及以上是成年人，不到 18 岁是儿童。

[`examples/tour/09-data.omn`](../examples/tour/09-data.omn)

```
DataProperty: hasAge
    Characteristics: Functional

Class: Adult
    EquivalentTo: hasAge some xsd:integer[>= 18]
Class: Child
    EquivalentTo: hasAge some xsd:integer[< 18]

Individual: Kim
    Facts: hasAge 30
Individual: Lee
    Facts: hasAge 7
```

**Kim 是成年人吗？**

```
$ scripts/dali.py type examples/tour/09-data.omn Kim Adult
  是  已证明：在本体的每一个模型里都成立
```

30 不小于 18。

**Lee 是成年人吗？**

```
$ scripts/dali.py type examples/tour/09-data.omn Lee Adult
  否  下面是反例模型：它满足全部公理，但结论在 x0 处不成立
  ── 模型 ────────────────────────────────────────
  x0 (Lee)  Child    hasAge → x2
  x1 (Kim)  Adult    hasAge → x3
  x2 = 7
  x3 = 30
```

Lee 7 岁，是 Child。模型里数值也作为元素显示出来。

**能既是成年人又是儿童吗？**

```
$ scripts/dali.py sat examples/tour/09-data.omn 'Adult and Child'
  否  已证明：不存在任何模型
```

不能：唯一的年龄（`Functional`）没法同时落在 18 的两边。

*动手试试* — 把 Lee 的年龄改成 18。

## 10. “我不知道” (the limits)

每个数都有下一个数，每个数最多一个前一个数，零没有前一个数。只有无限的世界能满足它。

[`examples/tour/10-unknown.omn`](../examples/tour/10-unknown.omn)

```
ObjectProperty: next
ObjectProperty: previous
    InverseOf: next
    Characteristics: Functional

Class: Number
    SubClassOf: next some Number

Individual: zero
    Types: Number, not (previous some owl:Thing)
```

**它自洽吗？**

```
$ scripts/dali.py check examples/tour/10-unknown.omn
  不知道  the model built by the reasoner failed the check (a reasoner bug, cyclic definitions, or only infinite models exist)
```

自洽，但它的每个模型都是无限的。Dali 对“自洽”的凭据是一个可核对的有限模型，拿不出来就说不知道，而不是猜。“是”和“否”永远有凭据；终止性和完备性没有证明。

*动手试试* — 删掉 `Characteristics: Functional`：这时多个数可以共用前一个数，有限的环就是模型了，答案变成“是”。

