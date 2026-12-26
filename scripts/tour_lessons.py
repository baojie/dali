"""The lessons of scripts/tour.py. A question is (command of dali.py, its arguments, expected
answer, question, explanation); the expected answer is checked by tests/test_tour.py."""


def T(en, zh):
    return {"en": en, "zh": zh}


def lesson(file, logic, title, intro, questions, exercise):
    return {"file": file, "logic": logic, "title": title, "intro": intro, "questions": questions, "try": exercise}


LESSONS = [
    lesson("01-hello.omn", "class hierarchy",
           T("Hello, world", "Hello, world"),
           T("Three classes and one individual: cats are animals, and Tom is a cat.",
             "三个类、一个个体：猫是动物，Tom 是猫。"),
           [("type", ["Tom", "Animal"], "true",
             T("Is Tom an animal?", "Tom 是动物吗？"),
             T("Nobody wrote \"Tom is an animal\". It follows: that is reasoning.",
               "没有人写过“Tom 是动物”。它是推出来的，这就是推理。")),
            ("type", ["Tom", "Dog"], "false",
             T("Is Tom a dog?", "Tom 是狗吗？"),
             T("NO means \"it does not follow\", not \"Tom is surely not a dog\": nothing forbids a cat "
               "from also being a dog. The model shows a world that obeys every axiom where Tom is not one.",
               "“否”的意思是“推不出来”，而不是“Tom 肯定不是狗”：没有公理禁止一只猫同时是狗。"
               "模型给出的是一个遵守全部公理、而 Tom 不是狗的世界。"))],
           T("Add `DisjointWith: Cat` under `Class: Dog`, then ask `sat FILE \"Cat and Dog\"`.",
             "在 `Class: Dog` 下加一行 `DisjointWith: Cat`，再问 `sat 文件 \"Cat and Dog\"`。")),
    lesson("02-logic.omn", "ALC: and, or, not",
           T("Contradictions", "发现矛盾"),
           T("Birds are flying animals; penguins are birds that do not fly. Something is wrong here.",
             "鸟是会飞的动物；企鹅是不会飞的鸟。这里面有问题。"),
           [("classify", [], ([("Bird", "Animal"), ("Bird", "Flyer")], ["Penguin"]),
             T("What is the class hierarchy?", "类的层次结构是什么？"),
             T("Penguin is unsatisfiable: the definitions allow no penguin at all. Finding such modeling "
               "errors is one of the main jobs of a reasoner.",
               "Penguin 不可满足：按这些定义，一只企鹅都不可能存在。找出这类建模错误是推理机的主要用途之一。")),
            ("sat", ["Bird"], "true",
             T("Can there be a bird?", "能有鸟吗？"),
             T("Yes, and here is one (x1, marked ?). The ontology is fine for birds; only penguins break.",
               "能，这就是一只（标 ? 的 x1）。对鸟来说本体没问题，出问题的只有企鹅。"))],
           T("Change `Bird and not Flyer` to `Bird` and classify again.",
             "把 `Bird and not Flyer` 改成 `Bird`，再做一次 classify。")),
    lesson("03-exists-forall.omn", "ALC: some, only",
           T("Relations, and what you do not know", "关系，以及你不知道的事"),
           T("Now things are related. `some` asks for at least one such relation, `only` restricts all of them. "
             "Alice has a child Bob, who is a doctor.",
             "现在事物之间有关系了。`some` 要求至少有一个这样的关系，`only` 限制所有的。"
             "Alice 有个孩子 Bob，Bob 是医生。"),
           [("type", ["Alice", "DoctorParent"], "true",
             T("Does Alice have a child who is a doctor?", "Alice 是“有医生孩子的家长”吗？"),
             T("Yes: Bob is enough for `some`.", "是：`some` 有 Bob 一个就够了。")),
            ("type", ["Alice", "ProudParent"], "false",
             T("Are all of Alice's children doctors?", "Alice 的孩子全是医生吗（ProudParent）？"),
             T("We know one child, not that there is no other. In the model Alice has a second child (x2) "
               "who is no doctor. This is the open world assumption: what is not stated is not false.",
               "我们知道一个孩子，但不知道有没有别的。模型里 Alice 还有第二个孩子（x2），不是医生。"
               "这叫开放世界假设：没说的事并不等于假。"))],
           T("Add `Types: Person, hasChild max 1 owl:Thing` to Alice and ask again.",
             "给 Alice 改成 `Types: Person, hasChild max 1 owl:Thing`，再问一次。")),
    lesson("04-transitive.omn", "SH: transitive roles, role hierarchy",
           T("Ancestors", "祖先"),
           T("A parent is an ancestor, and an ancestor of an ancestor is an ancestor. Carol's parent is Dan, "
             "Dan's parent is Eve, and Eve is noble.",
             "父母是祖先，祖先的祖先还是祖先。Carol 的父母是 Dan，Dan 的父母是 Eve，Eve 是贵族。"),
           [("type", ["Carol", "hasAncestor some Noble"], "true",
             T("Does Carol have a noble ancestor?", "Carol 有贵族祖先吗？"),
             T("Two rules combine: hasParent is below hasAncestor, and hasAncestor is transitive. Note that "
               "the class in the question is written on the spot.",
               "两条规则合起来：hasParent 是 hasAncestor 的子关系，hasAncestor 又是传递的。"
               "注意问题里的类是现场写的，本体里并没有。")),
            ("type", ["Carol", "hasParent some Noble"], "false",
             T("Is one of Carol's parents noble?", "Carol 的父母里有贵族吗？"),
             T("Ancestors are not parents. In the model, only Eve is noble.",
               "祖先不等于父母。模型里只有 Eve 是贵族。"))],
           T("Remove `Characteristics: Transitive` and ask the first question again.",
             "删掉 `Characteristics: Transitive`，再问第一个问题。")),
    lesson("05-inverse.omn", "I: inverse roles",
           T("Reading a relation backwards", "把关系反过来读"),
           T("hasParent is the inverse of hasChild. Only Alice's side is written down.",
             "hasParent 是 hasChild 的逆关系。本体里只从 Alice 这一侧写了事实。"),
           [("type", ["Bob", "DoctorsChild"], "true",
             T("Is Bob the child of a doctor?", "Bob 是医生的孩子吗？"),
             T("\"Alice hasChild Bob\" is also \"Bob hasParent Alice\".",
               "“Alice hasChild Bob”同时就是“Bob hasParent Alice”。"))],
           T("Delete the `InverseOf` line and ask again: you get a counter-model.",
             "删掉 `InverseOf` 那一行再问：你会看到一个反例模型。")),
    lesson("06-counting.omn", "Q, F: counting",
           T("Counting", "数数"),
           T("Everyone has at most one father (`Functional`). Fay's fathers are listed as Ed and Frank.",
             "每个人最多一个父亲（`Functional`）。而 Fay 名下写了 Ed 和 Frank 两个父亲。"),
           [("type", ["Ed", "{Frank}"], "true",
             T("Are Ed and Frank the same person?", "Ed 和 Frank 是同一个人吗？"),
             T("A database would report an error. A reasoner concludes that two names denote one person, "
               "because nothing says they are different.",
               "数据库会报错。推理机则推出两个名字指的是同一个人，因为没有任何公理说他们不同。")),
            ("sat", ["Bicycle and Tricycle"], "false",
             T("Can something be both a bicycle and a tricycle?", "一个东西能既是两轮车又是三轮车吗？"),
             T("No: it would need exactly 2 and exactly 3 wheels.", "不能：它得恰好有 2 个又恰好有 3 个轮子。"))],
           T("Add `DifferentIndividuals: Ed, Frank` at the end and run `check`.",
             "在文件末尾加 `DifferentIndividuals: Ed, Frank`，再运行 `check`。")),
    lesson("07-nominals.omn", "O: nominals",
           T("Closed lists", "封闭的清单"),
           T("A color is red, amber or green and nothing else. A traffic light shows only colors; a broken one "
             "shows at least four things.",
             "颜色只有红、黄、绿，没有别的。红绿灯只显示颜色；坏掉的灯至少显示四样东西。"),
           [("sat", ["BrokenLight"], "false",
             T("Can there be a broken light?", "坏灯可能存在吗？"),
             T("Four different colors are needed and only three exist. `{Red, Amber, Green}` closes the list.",
               "需要四种颜色，而世上只有三种。`{Red, Amber, Green}` 把清单封死了。")),
            ("sat", ["TrafficLight"], "true",
             T("Can there be a traffic light?", "红绿灯可能存在吗？"),
             T("Yes. Note that the light in the model shows nothing: `only` does not require anything.",
               "可能。注意模型里的灯什么都没显示：`only` 并不要求一定有。"))],
           T("Change `min 4` to `min 3` and ask about BrokenLight again.",
             "把 `min 4` 改成 `min 3`，再问一次 BrokenLight。")),
    lesson("08-chains.omn", "R: role chains (SROIQ)",
           T("Composing relations", "关系的复合"),
           T("A parent's brother is an uncle: `hasParent o hasBrother` implies hasUncle.",
             "父母的兄弟是舅舅/叔叔：`hasParent o hasBrother` 推出 hasUncle。"),
           [("type", ["Gil", "hasUncle value Ivan"], "true",
             T("Is Ivan an uncle of Gil?", "Ivan 是 Gil 的叔伯吗？"),
             T("This is the step from OWL 1 to OWL 2 DL: new relations built from paths.",
               "这是从 OWL 1 到 OWL 2 DL 的一步：用路径构造出新关系。"))],
           T("Ask the other way round: `type FILE Ivan \"hasUncle value Gil\"`.",
             "反过来问：`type 文件 Ivan \"hasUncle value Gil\"`。")),
    lesson("09-data.omn", "(D): data values",
           T("Numbers", "数值"),
           T("Relations can point to data. Adults are 18 or older, children are younger.",
             "关系也可以指向数据。18 岁及以上是成年人，不到 18 岁是儿童。"),
           [("type", ["Kim", "Adult"], "true",
             T("Is Kim an adult?", "Kim 是成年人吗？"),
             T("30 is at least 18.", "30 不小于 18。")),
            ("type", ["Lee", "Adult"], "false",
             T("Is Lee an adult?", "Lee 是成年人吗？"),
             T("Lee is 7, a Child. The model shows the values as elements of their own.",
               "Lee 7 岁，是 Child。模型里数值也作为元素显示出来。")),
            ("sat", ["Adult and Child"], "false",
             T("Can someone be both?", "能既是成年人又是儿童吗？"),
             T("No: one age (`Functional`) cannot be on both sides of 18.",
               "不能：唯一的年龄（`Functional`）没法同时落在 18 的两边。"))],
           T("Give Lee `hasAge 18`.", "把 Lee 的年龄改成 18。")),
    lesson("10-unknown.omn", "the limits",
           T("\"I don't know\"", "“我不知道”"),
           T("Every number has a next number, each has at most one previous, and zero has none. Only an "
             "infinite world satisfies this.",
             "每个数都有下一个数，每个数最多一个前一个数，零没有前一个数。只有无限的世界能满足它。"),
           [("check", [], "unknown",
             T("Is this consistent?", "它自洽吗？"),
             T("It is, but every model is infinite. Dali's evidence for consistency is a finite model it can "
               "check, so it says UNKNOWN instead of guessing. YES and NO are always backed; termination and "
               "completeness are not proved.",
               "自洽，但它的每个模型都是无限的。Dali 对“自洽”的凭据是一个可核对的有限模型，拿不出来就说不知道，"
               "而不是猜。“是”和“否”永远有凭据；终止性和完备性没有证明。"))],
           T("Delete `Characteristics: Functional`: numbers may now share a previous one, a finite loop is a "
             "model, and the answer becomes YES.",
             "删掉 `Characteristics: Functional`：这时多个数可以共用前一个数，有限的环就是模型了，答案变成“是”。")),
]
