#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "前言", is-chapter: true)

形式证明助手是一些旨在帮助用户进行计算机验证证明的软件。我们通常称之Proof Assistant Interactive Theorem Prover Proof-Preventing Beasts为#[#strong[证明助手]]或#[#strong[交互式定理证明器]]，但一位沮丧的学生创造了「#[#strong[阻止证明的野兽]]」一词Theorem Prover Fear Improver来形容它，而语音识别软件则偶尔会将「#[#strong[定理证明器]]」误识别为「#[#strong[恐惧改进器]]」，敬请留意。

Formal Proof

#[#strong[严格证明与形式证明]] 交互式定理证明有其自己的术语，始于「证明」的概念。#[#strong[形式证明]]是用逻辑形式主义表达的逻辑论证。在本文中，「形式」表示「逻辑的」或「基于逻辑的」。逻辑学家，也就是研究逻辑学的数学家，在计算机出现之前的几十年里就在纸上进行形式证明。但如今，形式证明几乎总是使用证明助手来完成。

相比之下，#[#strong[非形式证明]]就是数学家通常所说的证明。这类证明通常用 LATEX 或黑板完成，也被称为「纸笔证明」。其详细程度可能差异很大，诸如「显然」、「清楚地」Rigorous Proof和「不失一般性」之类的短语将部分证明负担转移给了读者。#[#strong[严格证明]]则是一种非常详细的非形式证明。

证明助手的主要优势在于，它们能够运用精确的逻辑，帮助学生构建高度可靠、无歧义的数学陈述证明。它们可以用来证明任意高级的结果，远远超越了玩具示例和逻辑谜题。形式证明还能帮助学生理解有效定义或有效证明的构成。引用 Scott Aaronson 的话:1

我还记得自己曾经批改过数百份试卷，学生们一开始只是假设需要证明的内容，或者一页一页地写满胡言乱语，希望在一片混乱中，他们#[#strong[可能]]会偶然说出一些正确的话。

当我们发展一个新理论时，形式证明可以帮助我们探索它。当我们推广、重构或以其他方式修改现有证明时，形式证明非常有用，就像编译器帮助我们开发正确的程序一样。形式证明提供了高度的可信度，使其他人更容易对其进行审查。此外，形式证明可以构成经过验证的计算工具（例如，经过验证的计算机代数系统）的基础。#[#strong[成功案例]] 在数学和计算机科学领域，辅助证明已取得诸多成功。数学形式化领域的一些里程碑式成果包括:Gonthier 等人证明四色定理 \[7\]，Gonthier 等人证明奇数阶定理 \[8\]，Hales 等人证明开普勒猜想 \[11\]，以及 Buzzard 等人定义完美拟态空间 \[5\]。该领域最早的研究始于 20 世纪 60 年代，由 Nicolaas de Bruijn 及其同事在一个名为 AUTOMATH 的系统中开展。2

1#link("https://www.scottaaronson.com/teaching.pdf")[https:\/\/www.scottaaronson.com\/teaching.pdf]

包括 AMD \[26\] 和英特尔 \[12\] 在内的一些公司一直在使用证明助手来验证其设计。在学术界，一些里程碑式的成果包括操作系统内核 seL4 \[14\] 和 CertiKOS \[10\] 的验证，以及经过验证的编译器 CompCert \[17\]、JinjaThreads \[20\] 和 CakeML \[16\] 的开发。

#[#strong[证明助手]] 全球范围内，有许多正在开发或使用的证明助手。以下列出了一些主要的助手，按其逻辑基础进行分类:

Set Theory

#[#strong[集合论]]:Isabelle\/ZF、Metamath、Mizar；

Simple Type Theory

#[#strong[简单类型论]]:HOL4、HOL Light、Isabelle\/HOL、PVS；

Dependent Type Theory

#[#strong[依值类型论]]:Agda、Lean、Matita、Rocq（以前叫做 Coq）；

First-Order Logic

类 Lisp 的#[#strong[一阶逻辑]]:ACL2。

有关证明助手和交互式定理证明的历史，我们参考了 Harrison、Urban 和 Wiedijk撰写的资料丰富的章节 \[13\]。

#[#strong[Lean]] Lean 是一个证明助手，主要由 Leonardo de Moura（亚马逊网络服务，AWS）自 2012 年以来开发。其数学库 #[#strong[mathlib]] 最初由 Jeremy Avigad（卡内基梅隆大学，CMU）领导开发，现由 Lean 用户社区维护并进一步扩展 \[21\]。3

本指南使用 Lean 版本 v4.24.0，#[#strong[mathlib]] 修订版 f897ebcf72cd16f8，以及一些扩展，收集在名为 #[#strong[LoVelib]] 的小型库中。4 虽然这只是一个研究项目，还存在一些不完善的地方，但 Lean 非常适合用于交互式定理证明教学，原因如下:

它具有表达能力很强且非常有趣的，基于#[#strong[归纳构造演算]]（一种#[#strong[依值类型论]]）的逻辑。

它扩展了经典公理和#[#strong[商类型]]，使其可用于验证数学。

它包含一个便捷的元编程框架，可用于编写自定义证明的自动化程序。

它通过 Visual Studio Code 插件包含一个现代化的用户界面。

它具有非常易读且完备的文档。

它是开源的。

2#link("https://www.win.tue.nl/automath/")[https:\/\/www.win.tue.nl\/automath\/]

3#link("https://github.com/leanprover-community/mathlib4")[https:\/\/github.com\/leanprover-community\/mathlib4]

4#link("https://github.com/lean-forward/logical_verification_2026/raw/main/lean/LoVe/LoVelib.lean")[https:\/\/github.com\/lean-forward\/logical\_verification\_2026\/raw\/main\/ lean\/LoVe\/LoVelib.lean]

Lean 的核心库仅包含基本定义和工具。#[#strong[mathlib]] 则提供了更多功能。尽管名为 #[#strong[mathlib]]，但它不仅仅是一个数学库，它还在 Lean 的核心库之上提供了大量的自动化功能，满足了人们对现代证明助手的需要。

#[#strong[关于本指南]] 本指南最初是作为阿姆斯特丹自由大学理学硕士课程《逻辑验证》（LoVe）的配套课程而设计的。其主要目的是教授交互式定理证明。Lean 是手段，而非目的本身。因此，本指南并非旨在成为全面的 Lean 教程⸺ 为此，我们推荐 Lean 4 定理证明 \[?\]。本指南也不能替代练习和作业。定理证明不是用来看的，它只能通过实践来学习。

具体来说，你的目标是:

学习交互式定理证明的基本理论和技术；

学习如何使用逻辑作为一种精确的语言来建模系统并描述它们的性质；

熟悉一些证明助手可以成功应用的领域，例如函数式编程、命令式编程语言的语义以及数学；

培养可应用于大型项目的实践技能（无论是个人项目、硕士、博士项目还是工业界）；

能够转换到其他证明助手并应用所学的知识；

对该领域有充分的了解，可以开始阅读在国际会议（例如《认证程序与证明》（CPP）和《交互式定理证明》（ITP））或期刊（例如《自动推理杂志》（JAR））上发表的相关科学论文。

具备良好的 Lean 知识后，应该可以轻松迁移到其他基于依值类型论的证明助手，例如 Agda 或 Rocq，或者基于简单类型论的系统，例如 HOL4 或 Isabelle\/HOL。

本指南的一个重要特点是，它与 Knuth 的 TEXbook \[15\] 一样，并非总是说实话。为了简化阐述，本书提出了一些关于 Lean 的基本但错误的论断。大多数这些论断都会在后续章节中得到纠正。与 Knuth 一样，我们认为「这种故意撒谎的技巧实际上会让你更容易学习这些理念。一旦你理解了一个简单但错误的规则，用它的例外来补充它就不难了。」

本指南附带的 Lean 文件可在公共源码库中找到。5 文件的命名方案遵循本指南的章节名，因此，#[#strong[LoVe07\_EffectfulProgramming\_Demo.lean]] 是与课堂上复习的第 7 章「副作用编程」对应的主文件，#[#strong[LoVe07\_EffectfulProgramming\_ ExerciseSheet.lean]] 是习题表，而 #[#strong[LoVe07\_EffectfulProgramming\_Homework]]-#[#strong[Sheet.lean]] 是家庭作业表。

我们非常感谢#[#strong[《Lean 4 定理证明》]]\[2\] 和#[#strong[《具体语义: Isabelle\/HOL 描述》]]\[23\]的作者，他们教会了我们 Lean 和编程语言语义学。他们的许多想法都体现在了本指南中。

5#link("https://github.com/Lean-zh/LoVe2026-zh/")[https:\/\/github.com\/Lean-zh\/LoVe2026-zh\/]

我们感谢 Robert Lewis 和 Assia Mahboubi 对本指南的组织和重点提出的宝贵意见。我们感谢 Kiran Gopinathan 和 Ilya Sergey 分享了第 2 章脚注 3 中提到的轶事，并允许我们进一步分享。我们感谢 Daniel Fabian 设计了本指南的第一个平板电脑优化版本。我们感谢 Paul Chisholm 撰写了相关 Lean 文件中的一些评论。我们感谢 Pietro Monticone 随着 Lean 和 #[#strong[mathlib]] 的发展而帮助更新 Lean 文件。We thank Moritz Roos for completing a proof about the real numbers, which is now included in the main Lean file associated with Chapter 14. We thank Henrik Böving for his comments on the Lean files associated with the guide. 我们感谢 Moritz Roos 完成了关于实数的证明，该证明现在包含在第 14 章对应的主 Lean 文件中。我们感谢 Henrik Böving 对与本指南相关的 Lean 文件提出的意见。我们感谢 Mark Summerfield 提出的许多文本建议。最后，我们感谢 Fabian Axer Avila、Chris Bailey、Kevin Buzzard、Paul Chisholm、Dominique Danco、Raufs Dunamalijevs、Wan Fokkink、Lina Gerlach、Alexandra Graß、Robert Lewis、Alexandre Rademaker、Antonius Danny Reyes、Robert Schütz、Kristina Sojakova、Patrick Thomas、Balazs Toth、Richard Tscharke、Huub Vromen、Floris Westerman、Wijnand van Woerkom和 Yiming Xu 报告了他们在本指南早期版本中发现的错别字和一些更严重的错误。如果您发现本文中存在任何错误，请告知对应的作者。6

#[#strong[特殊符号]] 在本指南中，我们假设你使用 Visual Studio Code 及其「lean4」扩展来编辑#[#strong[.lean]] 文件。Visual Studio Code 允许你通过输入反斜杠  后跟 ASCII 标识符来输入 Unicode 符号。例如，→、∀ 或 ∈ 可以通过输入#[#strong[-\>]]、#[#strong[\* 或 ]]\* 并按下 Tab 键或空格键来输入。我们将自由使用这些符号。作为参考，我们提供了本指南中使用的主要非 ASCII 符号列表，并为每个符号提供了其对应的 ASCII 表示形式。在 Visual Studio Code 中，按住 Control 键或 Command 键的同时将鼠标悬停在某个符号上，就能看到该符号的不同输入方式。

6Jasmin Blanchette \(#link("mailto:jasmin.blanchette@ifi.lmu.de")[jasmin.blanchette\@ifi.lmu.de]\)

¬ Λ \<\/td\>

and V

→ -\> ↔ &

lt;-\> A 

3

≤ &

lt;= ≥

&gt;=

≠

≈

1#[#sub[]]

∅ \<\/td\>

empty U \<\/td\>

union

n

∈

o

← &

lt;-

⇒

=\> ⇒ =

=\>

\[\[\]

+ ```text
                   α</td><td>\a</td></tr><tr><td>β</td><td colspan=2>\b                        Y</td><td>\g                        ε</td><td>\e</td></tr><tr><td>σ</td><td colspan=2>\s                         0</td><td>\0                        1</td><td>\1</td></tr><tr><td>2</td><td colspan=2>\2                        3</td><td rowspan=3 colspan=2>\4 \6                              \77 \9</td></tr><tr><td>5</td><td>\5</td><td></td></tr><tr><td>8</td><td>18</td><td></td></tr></table>
```

#[#strong[第一部分]]

#[#strong[基础]]
