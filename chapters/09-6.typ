#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "6. 归纳谓词", is-chapter: true)

Inductive Predicate

#[#strong[归纳谓词]]，或归纳定义的命题，是一种指定类型为 #[#strong[⋯ → Prop]] 的函数的便捷方式。它能让人联想到形式系统（第 1.3 节）和 Prolog 风格的逻辑编程。但 Lean 比Prolog 的表达能力强得多，为此我们需要做一些工作来建立定理，而不仅仅是运行Prolog 解释器。看待 Lean 的一种视角是:


$ mono(L e a n = "函数式编程" + "逻辑编程" + "更多逻辑") $


= 6.1 入门示例 <section>

除非你接触过 Prolog 或逻辑编程，否则你可能会好奇归纳谓词是什么，以及它们为什么有用。我们首先回顾三个展示其多种用途的示例:偶数、网球比赛和自反传递闭包。

= 6.1.1 偶数 <section>

数学家经常将特定集合定义为满足某些标准的最小集合。考虑以下定义:

Even Natural Number

#[#strong[偶自然数]]的集合 E 被定义为在以下规则下封闭的最小集合 S:

+ $( 0 ) in ( cal S ) ;$
+ 对于每个 $k in NN$ ，如果 $k in S$ ，那么 $p m b ( k ) + 2 in sans(S) _ ( circle.tiny )$

根据 Knaster–Tarski 定理，这样的集合是存在的。

（上一句话通常会省略。）我们很容易相信 E 包含了所有的偶数，且仅包含这些数。让我们带上数学家的帽子，证明 4 是偶数:

根据规则 \(1\)，我们有 $( sans(0) ) in E _ ( sans(0) )$

因此，根据规则 \(2\)（取 k := 0），我们有 $2 in E _ ( circle.tiny )$

由此，根据规则 \(2\)（取 k := 2），我们有 $4 in E$ ，证毕。

相比之下，计算机科学家可能会使用一个由两个#[#strong[推导规则]]组成的形式系统来指定相同的集合:


$ frac(bold(E) in bold(E), bold(0) in bold(E)) quad "或" quad frac(bold(k) in bold(E), bold(k) + 2 in bold(E)) quad bold(A) bold(D) bold(I) bold(w) bold(0)_(k) $


Derivation Tree

那么证明就是一棵#[#strong[推导树]]:


$ frac(( b o x e d ( 0 in E ) ) ( b o x e d ( 2 in E ) ) ( b o x e d ( 4 in E ) ), ( sans(Z E R O) ) ( sans(A D D T W O) _ ( 0 ) ) ( b o x e d ( 4 in E ) )) $


如果我们自上而下阅读，证明是正向的；如果我们自底向上阅读，证明就是逆向的。

归纳谓词是逻辑学家实现相同结果的方式。在 Lean 中，我们不会定义一个集Characteristic Predicate合，而是归纳地定义一个#[#strong[刻画谓词]]:


$ ( ) & ( ( ) sans(i n d u c t i v e quad E v e n quad : quad N quad -> quad P r o p quad w h e r e) ) ( ) & ( ( ) quad sans(~ | quad z e r o quad : quad E v e n quad 0) ) ( ) & ( ( ) quad sans(~ | quad a d d "_" t w o quad : quad v k quad : quad N "," quad E v e n quad k quad -> quad E v e n quad ( k quad + quad 2 )) ) $


这看起来应该很熟悉。除了使用 #[#strong[Prop]] 代替 #[#strong[Type]] 之外，我们还使用了相同的语法来定义归纳类型。根据 PAT 原理，在 Lean 中，归纳类型和归纳谓词是由同一种机制提供的。

Introduction Rule

上面的命令定义了一个一元谓词 #[#strong[Even]] 以及两个#[#strong[引入规则 Even.zero]] 和 #[#strong[Even.add\_two]]，它们可用于证明形如 #[#strong[⊢ Even]] …的目标。回想一下，一个符号（例如 #[#strong[Even]]）的引入规则是一个结论包含该符号的定理（第 4.3 节）。根据 PAT 原理，#[#strong[Even n]] 可以被视为像 #[#strong[Vec α n]]（第 5.10 节）那样的依值归纳类型，而 #[#strong[Even.zero]] 和 #[#strong[Even.add\_two]]则是像 #[#strong[Vec.nil]] 和 #[#strong[Vec.cons]] 那样的构造子。

如果我们将 Lean 的定义翻译回中文，我们会得到类似上面的 Knaster–Tarski 风格的定义:

以下子句定义了偶数。

+ 0 是偶数；

= 6.1. 入门示例 <1>

+ 若 k 是偶数，则任何形如 #[#strong[k + 2]] 的数都是偶数。

任何其他数都不是偶数。

Unfold值得注意的是，归纳定义的符号没有定义。因此，我们不能使用 #[#strong[simp展开]]它们的定义。唯一可用的推理原则是引入和消去。

作为一个热身练习，这里是 #[#strong[Even 4]] 的证明:

```txt
theorem Even_4 :
    Even 4 :=
  have Even_0 : Even 0 :=
    Even.zero
  have Even_2 : Even 2 :=
    Even.add_two _ Even_0
  show Even 4 from
    Even.add_two _ Even_2
```

例如，证明项 #[#strong[Even.add\_two \_ Even\_0]] 的类型为 #[#strong[Even \(0 + 2\)]]，它在计算意义下语法等价于 #[#strong[Even 2]]，因此在类型检查器看来是相等的。下划线代表 0。

得益于归纳定义的「无杂质」保证，#[#strong[Even.zero]] 和 #[#strong[Even.add\_two]] 是构造 ⊢ #[#strong[Even]] …的证明仅有的两种方式。通过检查结论 #[#strong[Even 0]] 和#[#strong[Even \(k + 2\)]]，我们发现永远不存在证明 1 是偶数的风险。

看待上述归纳定义的另一种方式如下:第一行引入了一个谓词，而第二行和第三行引入了我们希望该谓词满足的公理。相应地，我们可以写成:

```txt
opaque Even : ℕ → Prop
axiom Even.zero : Even 0
axiom Even.add_two : ∀k : ℕ, Even k → Even (k + 2)
```

这里将 #[#strong[inductive]] 替换为 #[#strong[opaque]]，将 | 替换为 #[#strong[axiom]]。

但这个公理性版本没有告诉我们 #[#strong[Even]] 什么时候为假。我们无法用它来证明#[#strong[¬ Even 1]] 或 #[#strong[¬ Even 17]]。据我们所知，#[#strong[Even]] 对所有自然数都可能为真。相比之下，归纳定义保证了我们获得满足引入规则 #[#strong[Even.zero]] 和 #[#strong[Even.add\_two]] 的最小谓词（即「最假」的谓词），并提供消去和归纳原则，允许我们证明#[#strong[¬ Even 1]]、#[#strong[¬ Even 17]]或 #[#strong[¬ Even \(2 \* n + 1\)]]。

既然我们可以定义递归函数，为什么还要麻烦地使用归纳谓词呢？事实上，以下定义是完全合法的:

```txt
def evenRec : ℕ → Bool
  | 0    => true
  | 1    => false
  | k + 2 => evenRec k
```

每种风格都有其优缺点。递归版本迫使我们指定一个假的情况（第二个等式），并且迫使我们考虑停机问题。另一方面，由于它具有等式性和计算性，因此它能很好地与#[#strong[rfl]]、#[#strong[simp]]、#[#strong[\#eval]] 和 #[#strong[\#reduce]] 配合使用。归纳版本可以说更加地抽象和优雅，每个引入规则都是独立声明的。我们可以添加或删除规则，而无需考虑停机或可执行性。

定义 #[#strong[Even]] 的另一种方式是使用取模运算符（%）进行非递归定义:

$& ( mono(d e f quad e v e n N o n r e c quad ( k quad : quad N ) quad : quad P r o p quad : = quad) ) & ( quad mono(k) \% quad 2 quad = quad emptyset )$

数学家可能更喜欢这个版本。但归纳版本是一个方便的「Hello, World!」示例，类似于许多现实的归纳定义。它可能只是个玩具，但它是个有用的玩具。

= 6.1.2 网球比赛 <section>

= Transition System <transition-system>

#[#strong[迁移系统]]由连接「前」状态和 $u n d e r s e t (sans(L o v e a l l))(sans(T) "后工" )$ 状态的迁移规则组成。作为迁移系统的范例，我们考虑网球比赛中从 0–0（「#[#strong[双方零分]]」）开始可能的迁移。网球比赛也是一个玩具示例，但在第 9 章中，我们将以类似的风格将命令式编程语言的语义定义为迁移系统。

以下摘录自国际网球联合会的《网球规则》，介绍了网球的计分规则。

标准局的计分方式如下，发球方的得分先报:


$ & "零分" & & - "下翠开" & "第一分" & & - "下" 15 r f l o o r & "第二分" & & - "下" 30 r f l o o r & "第三分" & & - "下" 40 r f l o o r & "第四分" & & - "儒" r f l o o r $


但如果每位球员\/每对球员都赢得了三分，比分就是 $Gamma _( "平分小" )^(sans(D e u c e))$ 「平分」之Advantage后，赢得下一分的球员\/球员对获得 $& u p a r r o w _( "占先山" ) circle.tiny & underline(u p a r r o w _(sans(a i m e)))$ 如果该球员\/球员对也赢得了下一分，则该球员\/球员对赢得该「局」；如果对方球员\/球员对赢得了下一分，比分再次变为「平分」。球员\/球员对需要在「平分」之后立即连赢两分才能赢得该「局」。

我们首先定义一个归纳类型来表示比分:

```txt
inductive Score : Type where
  | vs      : ℕ → ℕ → Score
  | advServ : Score
  | advRecv : Score
  | gameServ : Score
```

= 6.1. 入门示例 <2>

```txt
| gameRecv : Score
```

诸如 30–15 之类的比分表示为 #[#strong[Score.vs 30 15]]，我们也将使用中缀记法将其记Love Deuce作 #[#strong[30]] – #[#strong[15]]。我们忽略了计分规则中一些最繁琐的方面，将「#[#strong[零分]]」记作 0，将「#[#strong[平分]]」记作 #[#strong[40]] – #[#strong[40]]。如果愿意，我们可以引入诸如 #[#strong[def love : ℕ := Score.vs 0 0]] 之类的别名。

下一阶段是引入一个二元谓词 #[#strong[Step]]，它确定迁移是否可能:

```txt
nductive Step : Score → Score → Prop where
 | serv_0_15     : ∀n, Step (0 – n) (15 – n)
 | serv_15_30    : ∀n, Step (15 – n) (30 – n)
  serv_30_40     : ∀n, Step (30 – n) (40 – n)
 | serv_40_game : ∀n, n < 40 → Step (40 – n)
  Score.gameServ
 | serv_40_adv : Step (40 – 40) Score.advServ
 | serv_adv_40 : Step Score.advServ (40 – 40)
 | serv_adv_game : Step Score.advServ Score.gameServ
 | recv_0_15     : ∀n, Step (n – 0) (n – 15)
   recv_15_30    : ∀n, Step (n – 15) (n – 30)
 | recv_30_40    : ∀n, Step (n – 30) (n – 40)
 | recv_40_game : ∀n, n < 40 → Step (n – 40)
  Score.gameRecv
   recv_40_adv : Step (40 – 40) Score.advRecv
 | recv_adv_40 : Step Score.advRecv (40 – 40)
 | recv_adv_game : Step Score.advRecv Score.gameRecv
```

令 #[#strong[s ↝ t]] 作为 #[#strong[Step s t]] 的简写。一场比赛是一条链 #[#strong[s₀ ↝ s₁ ↝ s₂ ↝ ⋯ ↝ s]]n其中 #[#strong[s₀]] = 0 – 0，且从 #[#strong[s]]n 无法进行任何迁移。该谓词允许诸如 #[#strong[15]] – #[#strong[99 ↝ 30]] – #[#strong[99]]之类的无意义迁移，但由于比分 #[#strong[15]] – #[#strong[99]] 无法从「双方零分」（0–0）达到，因此这些迁移是无害的。

有了形式化定义，我们就可以提出并正式回答以下问题:比赛是否有最大长度？有多少种不同的最终比分？从「双方零分」开始是否能达到 15–99？比分是否可能回到 0–0？让我们使用 Lean 来反驳最后一项断言:

```txt
theorem no_Step_to_0_0 (s : Score) :
    ¬ s ↝ 0 – 0 :=
  by
    intro h
    cases h
```

下图总结了哪些比分可以从哪些比分到达:

#image("/images/inline-004.jpg", alt: "")

= 6.1.3 自反传递闭包 <section>

Binary Relation Reflexive Transitive Closure Informally

归纳谓词一个特别有用的应用是#[#strong[二元关系]] r 的#[#strong[自反传递闭包]] $r ^ ( * )( ) _ ( circle.tiny )$ 。#[#strong[非形式地]]， $r ^ ( * )$是表示 r 的零次或多次步骤的关系。例如，如果 r 对应于在迁移系统中（如自动机）执行一次迁移，那么 $r ^ ( * )$ 则对应于执行任意步数（包括零步）。作为一个更具体的例子，请考虑以下情况:


$ ( sans(r) ) & ( ( ) = \{ ( 1 , 2 ) , ( 2 , 4 ) , ( 4 , 8 ) \} ) ( sans(r) ^ ( * ) ) & ( ( ) = \{ ( sans(n) , sans(n) ) | sans(n) in NN \} union \{ ( 1 , 2 ) , ( 1 , 4 ) , ( 1 , 8 ) , ( 2 , 4 ) , ( 2 , 8 ) , ( 4 , 8 ) \} . ) $


星号（∗）算子通常被严格地定义为一个形式系统:


$ frac((a, b) in r, (a, b) in r^*) quad " RASE " quad frac((a, b) in r^*, (a, b) in r^*) quad " RRMS " $


这些规则将 r∗ 定义为包含 r（通过 Base）且满足自反性（通过 Refl）和传递性（通Smallest Relation Transitive Closure过 Trans）的#[#strong[最小关系]]。如果我们想定义#[#strong[传递闭包]] $r ^ ( + )$ ，只需省略 Refl 规则即可。如Reflexive Symmetric Closure果我们想要#[#strong[自反对称闭包]]，我们会将 Trans 规则替换为 Symm 规则。在形式系统中，我们只需声明我们希望为真的属性，而无需考虑停机或可执行性。

将上述推导规则直接翻译为归纳谓词的引入规则也很简单:

```ocaml
inductive Star {α : Type} (R : α → α → Prop) : α → α
   → Prop
where
  | base (a b : α) : R a b → Star R a b
  | refl (a : α)    : Star R a a
  | trans (a b c : α) : Star R a b → Star R b c → Star
    R a c
```

= 6.1. 入门示例 <3>

Relation Binary Predicate Pair我们将#[#strong[关系]]表示为#[#strong[二元谓词]]而非#[#strong[偶对]]的集合，将 #[#strong[\(a, b\) ∈ R]] 写作 #[#strong[R a b]]。关系Interchangeable Reflexive Transitive Closure和谓词是#[#strong[可互换]]的，但在证明助手中，谓词通常更方便使用。R 的#[#strong[自反传递闭包]]记作Introduction Rule #[#strong[Star R]]。请注意，a、b 和 c 在冒号左侧被声明为#[#strong[引入规则]]的参数。我们也可以写成:

```txt
| base : ∀a b : α, R a b → Star R a b
```

或者在另一个极端写成:

```txt
| base (a b : α) (hab : R a b) : Star R a b
```

所有这些形式都在#[#strong[逻辑和操作上等价]]。

归纳谓词的一般格式如下:

```txt
inductive 谓词名称 (参数 1 : 类型 1) . . . (参数 k : 类型 k) :
    k+1 → ⋯ →  k+p → Prop where
  | 规则名称 1 (参数 11 : 类型 11) . . . (参数 1m : 类型 1m ) :
    命题1
     ...
  | 规则名称 n (参数 n1 : 类型 n1) . . . (参数 nmn : 类型 nmn ) :
    命题n
```

其中每个命题 j 的结论必须是已定义的谓词 谓词名称在某些#[#strong[实参]]上的#[#strong[应用]]。Constructor Pattern这些参数可以是任意项；它们不需要是#[#strong[构造子模式]]。如果我们想让对应于参数的实Implicit参变成#[#strong[隐式]]的，也可以使用花括号 #[#strong[{ }]] 而非圆括号 #[#strong[\( \)]]。

上述 #[#strong[Star]] 的定义确实非常优雅。如果你仍然对此表示怀疑，请尝试将其实现为Recursive Function#[#strong[递归函数]]:

$( sans(d e f) ) & ( ( ) quad sans(s t a r R e c) quad \{ frak( a ) quad : quad sans(T y p e) \} quad ( sans(R) quad : quad frak( a ) quad -> quad frak( a ) quad -> quad sans(B o o l) quad ) quad : ) ( ) & ( ( ) quad frak( a ) quad -> quad frak( a ) quad -> quad sans(B o o l) quad : = )$

总结一下，归纳谓词 P 的每个引入规则由以下部分组成（从左到右）:

Name一个#[#strong[名称]]；

可能出现在规则中的#[#strong[变量]]；

必须满足的零个或多个#[#strong[条件]]，这些条件可能会#[#strong[递归地]]应用 P；

将 P 应用于某些参数，形成一个#[#strong[模式]]。

因此，对于规则 #[#strong[Star.base]]，模式是 #[#strong[Star R a b]]，条件是 #[#strong[R a b]]，变量是 a 和b。

= 6.1.4 反例 <section>

并非所有的归纳定义都允许一个#[#strong[最小解]]。最简单的反例是:

```txt
-- fails
inductive Illegal : Prop where
  | intro : ¬ Illegal → Illegal
```

如果 Lean 接受了这个定义，我们就可以用它来证明#[#strong[等价性 Illegal ↔ ¬ Illegal]]，从而很容易推导出 #[#strong[False]]。幸运的是，Lean 拒绝了这个定义:

```txt
    arg #1 of 'Illegal.intro' has a non positive
    occurrence of the datatypes being declared
   翻译：
    'Illegal.intro' 的第 1 个参数具有正在声明的数据类型的
non positive occurrence
    非正出现
        Nonpositive OccurrenceNegation
   它所抱怨的非正出现是指在否定下的 Illegal 出现。数学家会根据 Knaster–
       Monotonicity Condition
Tarski 定理的单调性条件不满足而拒绝该定义。
```

= 6.2 逻辑符号 <section>

虽然 #[#strong[Even]] 是本指南中第一个公开的归纳谓词，但前面的章节已经悄悄介绍了Equality Logical Symbol其他归纳谓词。其中第一个是#[#strong[相等]]（=），在第 2 章中引入，随后是#[#strong[逻辑符号 ∧]]、∨、↔、∃、#[#strong[True]] 和 #[#strong[False]]。它们的定义值得仔细研究:

```txt
inductive And (a b : Prop) : Prop where
  | intro : a → b → And a b

inductive Or (a b : Prop) : Prop where
  | inl : a → Or a b
  | inr : b → Or a b

inductive Iff (a b : Prop) : Prop where
  | intro : (a → b) → (b → a) → Iff a b

inductive Exists {α : Type} (P : α → Prop) : Prop where
  | intro : ∀a : α, P a → Exists P

inductive True : Prop where
  | intro : True

inductive False : Prop where
```

```txt
inductive Eq {α : Type} : α → α → Prop where
  | refl : ∀a : α, Eq a a
```

（严格来说，在 Lean 中，上述一些定义实际上是#[#strong[结构体]]而非归纳谓词，但区别Syntactic Sugar只是表面的。正如我们在第 5.5 节中看到的，结构体本质上是带有一些#[#strong[语法糖]]的单构造子归纳谓词。）

传统记法 #[#strong[P ∧ Q]]、#[#strong[∃x : α, P]] 和 #[#strong[x = y]] 等都是 $u n d e r s e t ( sans(a n d) )( sans(A n d) ) sans(P Q) . sans(E x i s t s) ( sans(f u n) sans(x) : sans(a) |-> sans(P) )$ 和Binder $E q times y$ 等的语法糖。请注意 #[#strong[fun]] 是如何充当全能#[#strong[绑定子]]的。

另请注意，#[#strong[False]] 没有构造子。不存在 #[#strong[False]] 的证明，就像不存在 #[#strong[Even 1]] 的证明一样。对于归纳谓词，我们只陈述我们希望为真的规则。

符号 ∀（包括其特例 →）直接内置于逻辑中，并未定义为归纳谓词。它也没有Introduction PrincipleAnonymous Function Elimination Principle显式的引入或消去规则。#[#strong[引入原理]] 是 #[#strong[匿名函数 fun x ↦ \_]]，而#[#strong[消去原理]]是函数应用 #[#strong[\_ u]]。

对于任何归纳谓词，只需指定引入规则即可。第 3.3 节和第 3.4 节中介绍的消去规则必须手动推导。

= 6.3 规则归纳 <section>

正如我们可以在归纳类型的项上进行归纳一样，我们也可以在归纳谓词的证明上进行归纳。例如，给定目标 #[#strong[h : Even n ⊢ P n]]，我们可以调用 #[#strong[induction h]] 并得到两个子目标，分别对应 #[#strong[Even.zero]] 和 #[#strong[Even.add\_two]]。这被称为「在 h 的推导Rule Induction结构上归纳」或简称为「#[#strong[规则归纳]]」，因为归纳是在谓词的引入规则（即证明项的构造子）上进行的。

看待规则归纳有两种方式:「满足……的最小谓词」视角和 $sans(T P A T j)$ 视角。要理解「满足……的最小谓词」视角，请回想一下，归纳定义将一个符号引入为满足引入规则的最小（即最假）谓词。相应地，Even 是满足性质 Q 0 和 ∀k, $sans(Q) sans(k) -> sans(Q) (sans(k) + 2)$的最小谓词 $sans(Q) _ ( 0 )$ 。因此，如果我们能证明对于某个谓词 P，性质 $sans(P) Theta$ 和 #[#strong[∀k, P k → P \(k + 2\)]] 成立，那么 P 要么是 #[#strong[Even]] 本身，要么比 #[#strong[Even]] 更大（即更真）。结果是，#[#strong[Even n]] 蕴含 #[#strong[P n]]，这正是我们证明目标 #[#strong[h :]] $sans(E v e n n) tack.r sans(P n)$ 所需要的。

「满足……的最小谓词」视角为规则归纳提供了一个很好的直观解释，可用于Informal Argument#[#strong[非形式论证]]中，例如以下关于「对于所有 n，#[#strong[Even n]] 蕴含 #[#strong[n %]] $2 = 0 . 1$ 的证明:

证明对假设 #[#strong[Even n]] 使用规则归纳。

情况 #[#strong[Even.zero]]:我们必须证明 #[#strong[0 %]] $2 = 0 .$ 这可以通过计算得出。

情况 #[#strong[Even.add\_two k]]:归纳假设是 #[#strong[k %]] $2 = 0 _ ( circle.tiny )$ 。我们必须证明#[#strong[\(k + 2\)]]

#[#strong[%]] $2 = 0 .$ 这可以通过基本算术推理得出。

Lean 证明具有相同的结构:

```txt
 theorem mod_two_Eq_zero_of_Even (n : ℕ) (h : Even n) :
     n % 2 = 0 :=
   by
     induction h with
     | zero            => rfl
     | add_two k hk ih => simp [ih]
PAT Principle
```

#[#strong[PAT 原理]]为我们提供了另一种看待规则归纳的有效方式。其核心思想是，在形如Dependent Inductive Type #[#strong[h : Even n ⊢ P\[h\]]] 的目标中对 h 进行规则归纳，完全类似于在#[#strong[依值归纳类型]]（例如#[#strong[Vec α n]]，见第 5.10 节）的值上进行结构归纳。将 #[#strong[P\[ \]]] 中 n 被替换为项 u 的变体记作 $sans(P) _ ( sans(u) ) [ sans(Gamma) ]$ ，我们得到以下子目标:


$ sans(k) : sans(N) , sans(h k) : sans(E v e n) sans(k) , sans(i) sans(h) : sans(P) _ ( sans(k) ) [ sans(h k) ] tack.r sans(P) _ ( sans(k) * 2 ) [ sans(E v e n) . sans(a d d) sans("_" t w o) sans(k) sans(h k) : sans(E v e n) ( sans(k) ast 2 ) ] $


这些实际上就是 #[#strong[induction]] 策略产生的子目标。

无论归纳谓词 Q 为何，计算子目标的步骤总是相同的:

+ 在 #[#strong[P\[h\]]] 中，将 h 替换为应用在一些新变量上的每一个可能的引入规则（例如#[#strong[Even.add\_two k hk]]），并在 #[#strong[P\[ \]]] 中对 n 进行实例化以使 #[#strong[P\[ \]]] 类型正确。这会产生与引入规则数量相等的子目标。
+ 将这些新变量（例如 k、#[#strong[hk]]）添加到本地#[#strong[语境]]中。
+ 为所有断言 Q …的新假设添加归纳假设。

注意上述假设中出现了 #[#strong[hk : Even k]]。在「满足……的最小谓词」视角中，它是缺失的，而且它并不是必不可少的，因为总是可以通过将 P 强化为#[#strong[Even n ∧ ⋯]] 的形式来恢复它。

在几乎所有的实际情况中，h 不会出现在 #[#strong[P\[h\]]] 中。我们可以简单地写作:

$tack.r sans(P) _ ( sans(0) ) quad sans(k) : sans(N) , sans(h k) : sans(E v e n) sans(k) , d o w n a r r o w sans(h) : sans(P) _ ( sans(k) ) tack.r sans(P) _ ( sans(k) + 2 )$

在极少数情况下，h 会出现在 #[#strong[P\[h\]]] 中。正如我们在第 5.7 节中尝试提取列表头部时看到的那样，证明可能作为子项出现在任意项中。

接下来，我们考虑#[#strong[自反传递闭包 Star R]]。给定目标 $( h ) : ( S t a r ) ( R ) times ( y ) tack.r ( P )$ ，对 h进行规则归纳会产生以下子目标，其中 $sans(P) _ ( sans(t) , sans(u) )$ 表示将 P 中的 x 和 y 分别替换为 t 和u 的变体:

```csv
                                                     a b : α, hab : R a b ⊢ Pa,b
                                                                    a : α ⊢ Pa,a
a b c : α, hab : Star R a b, hbc : Star R b c, ihab : Pa,b, ihbc : Pb,c ⊢ Pa,c
```

= 6.3. 规则归纳 <1>

这就是「证明助手」中「助手」这一方面发挥作用的地方。#[#strong[Star]] 的关键性质之Idempotence一是#[#strong[幂等性]]⸺ 对 #[#strong[Star R]] 应用 #[#strong[Star]] 不会有任何效果。这可以在 Lean 中如下证明，在等价性的 → 方向上使用规则归纳:

```txt
theorem Star_Star_Iff_Star {α : Type} (R : α → α →
   Prop)
      (a b : α) :
    Star (Star R) a b ↔ Star R a b :=
  by
    apply Iff.intro
     · intro h
      induction h with
      | base a b hab                  => exact hab
      | refl a                       => apply Star.refl
      | trans a b c hab hbc ihab ihbc =>
        apply Star.trans a b
         · exact ihab
         · exact ihbc
      intro h
      apply Star.base
      exact h
```

我们小心地为新出现的变量赋予直观的名称。在包含长的、自动生成的名称的目标中很容易迷失。第 3.8 节中介绍的清理策略在面对大型目标时也很有帮助。

我们可以用相等性而非等价性来更常规地陈述幂等性质:

```txt
@[simp] theorem Star_Star_Eq_Star {α : Type}
      (R : α → α → Prop) :
    Star (Star R) = Star R :=
  by
    apply funext
    intro a
    apply funext
    intro b
    apply propext
    apply Star_Star_Iff_Star
```

由于 Lean 的逻辑是#[#strong[经典]]逻辑，证明中使用了以下两个定理:

```txt
 funext : (∀x, ?f x = ?g x) → ?f = ?g
propext : (?a ↔ ?b) → ?a = ?b
```

Functional Extensionality

#[#strong[函数外延性]]（#[#strong[funext]]）指出，如果两个函数对所有输入都产生相等的结果，那Propositional Extensionality么这两个函数必然相等。#[#strong[命题外延性]]（#[#strong[propext]]）指出，命题的等价性与相等性是一致的。在这些短语中，外延性意味着类似于「所见即所得」的意思。虽然这些性质看Intuitionistic Logic起来显而易见，但有些证明助手是建立在较弱的、#[#strong[直觉主义逻辑]]之上的，在这些逻辑中，这些性质通常不成立。

我们将定理 #[#strong[Star\_Star\_Eq\_Star]] 注册为 #[#strong[simp]] 规则，因为以从左到右的重写规则来看，它确实用一个更简单的项替换了一个复杂的项。很难想象会有我们不希望 #[#strong[simp]] 将 #[#strong[Star \(Star]] …\) 重写为 #[#strong[Star]] …的情况。

对于规则归纳，我们使用 #[#strong[induction]] 策略。由于一些微妙的逻辑原因（这在Pattern MatchingRecursion第 12 章中会更加清晰），这里不允许通过#[#strong[模式匹配]]和#[#strong[递归]]进行规则归纳。

在第 5.4 节中，我们看到了一张并排的描述 #[#strong[Bool]] 和 #[#strong[Prop]] 解释的图表。该图表暗示存在无限数量的命题，但我们目前知道的恰好有两个命题:#[#strong[False]] 和 #[#strong[True]]。以下是修订后的图表:

Linear Arithmetic

#image("/images/inline-005.jpg", alt: "")

我们看到，只有两个命题，一个没有证明，另一个有若干证明。图中显示了三个证明。我们将在第 12 章中再次完善这幅图。

= 6.4 线性算术策略 <section>

= linarith <linarith>

#[#strong[linarith]] 策略可用于证明涉及#[#strong[线性算术]]等式（=）、不等式（\<、\>、≤ 和 ≥）以及非等式（≠）的目标。「线性」意味着不会出现乘法和除法，或者如果出现，则其中一个操作数必须是数字常量。例如， $2 s t a r x < y$ 是一个线性约束（可以改写为 $x + x < y$而 #[#strong[x \* y \< y]] 是非线性的。

= 6.5 消去 <section>

给定一个归纳谓词 Q，其引入规则通常具有 $forall . . . , dots.c -> sans(Q)$ …的形式，且可用于证明 #[#strong[⊢ Q]] …形式的目标。消去则以相反的方式工作:它从定理或假设 #[#strong[h : Q]] … 中提取信息。消去有多种形式:#[#strong[cases]] 和 #[#strong[induction]] 策略、模式匹配以及消去规则（例如 #[#strong[And.left]]）。

在 #[#strong[h : Q]] …上调用的 #[#strong[cases h]] 策略执行的规则归纳大致与 #[#strong[induction h]] 相同，但不产生任何归纳假设。我们在第 5 章中遇到了两个惯用法，现在终于可以分析它们了。

= 6.5. 消去 <1>

第一个惯用法是当 h 的形式为 #[#strong[l = r]] 时⸺即 #[#strong[Eq l r]]（第 6.2 节）。假设目标是$h : 1 = r + P [ h ] .$ 。第 6.3 节中介绍的步骤会产生子目标


$ sans(a) : sans(a) tack.r sans(P) _ ( sans(a) , sans(a) ) [ sans(E q . r e f l ( sans(a) )) c o l o n sans(a) = sans(a) ] $


其中 $sans(P) _ ( sans(t) ) , sans(u) [$ #[#strong[\]]] 代表 #[#strong[P\[ \]]] 的变体，其中 l 和 r 分别被 t 和 u 替换。（严格来说，无用的假设 $h : a = a$ 也会出现在子目标中 $1 _ ( circle.tiny )$ ）在实践中，#[#strong[P\[h\]]] 可能并不依赖于 $sans(h) _ ( circle.tiny )$ 此外，#[#strong[cases]] 会重用名称 l，而不会使用像 a 这样不同的名称。因此，我们会得到


$ l : a tack.r P _ ( l , l ) $


换句话说，原始目标中所有出现的 r 都被替换成了 $1 _ ( circle.tiny )$ 这对应于我们在第 5.7 节中观察到的行为。

第二个惯用法是策略 #[#strong[cases Classical.em Q]]，其中 Q 是一个命题。#[#strong[Classical.em Q]]部分是 $Q v not Q$ （即 $upright(o r) sans(Q) ( not sans(Q) )$ ，见第 6.2 节）的一个证明项。然后应用 #[#strong[cases]] 来消去 ∨ 联结词。假设目标是 #[#strong[⊢ P\[Classical.em]] $upright(Q J) _ ( circle.tiny )$ 根据 $upright(0 r)$ 谓词的定义，新的子目标是


$ sans(h Q : Q tack.r P [ 0 r "_" i n l "_" h Q : Q v "_" 0 ]) $



$ sans(h n Q) : sans(s m a l l ( s m a l l ( s m a l l ( s m a l l ( s m a l l ( s m a l l ( s m a l l ( s m a l l ( s m a l l ( s m a l l ( s m a l l ( s m a l l ( s m a l l ( s m a l l ( s m a l l ( s m a l l ( s m a l l ( s m a l l ( s m a l l ( s m a l l sans(~)( sans(~)( sans(~) )( sans(~)( ~ ( ) )( ( ( ) ) ) ) ) ) ) ) ) ) ) ) ) ) dots ))))))))))) $


不需要修改 P，因为 #[#strong[Or.inl hQ]] 和 #[#strong[Or.inr hnQ]] 具有与 #[#strong[Classical.em Q]] 相同的类型⸺即 $Q v s i m Q _ ( 0 )$ 在实践中，目标通常不包含 #[#strong[Classical.em]] $sans(Q) _ ( 1 )$ ，而仅仅是 ⊢ P，这样我们就得到子目标


$ sans(h Q : Q tack.r P) quad sans(h n Q : not Q tack.r P) $


同样，这也是我们在第 5.7 节中观察到的行为。

在结构化证明中，我们可以使用 #[#strong[match]] 表达式（第 5.4 节）来实现与 #[#strong[cases]] 相同的效果。这对于逻辑符号非常有效。然而，对于像 #[#strong[Even]] 和 #[#strong[Star]] 这样参数会随归Dependently Typed Pattern Matching纳而变化的谓词，我们最终会遇到#[#strong[依值类型模式匹配]]，这是很微妙的（见第 5.10 节）。通常，让 #[#strong[cases]] 来确定子目标的样式，比我们自己进行模式匹配要容易得多。我们将在下面回顾这两种风格的示例。

展开形如 $sans(Q) ( sans(c) dots )$ 的假设通常很有用，其中 c 是一个#[#strong[构造子]]或某些其他常量。Inversion Rule我们可以陈述并证明一个#[#strong[反转规则]]来支持这种消去推理。典型的反转规则具有以下形式:


$ forall x _ ( 1 ) dots.h x _ ( n ) , sans(Q) ( sans(c) x _ ( 1 ) dots.h x _ ( n ) ) -> ( exists dots.h , dots.c and dots.c ) or dots.c or ( exists dots.h , dots.c and dots.c ) $


将引入和消去合并为一个定理也很有用，这可以用于重写假设和子目标的目的。除了中间的联结词 $<->$ 之外，格式是相同的:


$ forall sans(x) _ ( sans(1) ) dots sans(x) _ ( sans(n) ) , sans(Q) ( sans(c) sans(x) _ ( sans(1) ) dots sans(x) _ ( sans(n) ) ) <-> ( exists dots , dots and dots ) or dots or ( exists dots , dots and dots ) $


#[#strong[Even]] 的反转规则如下所示:

```txt
theorem Even_Iff (n : ℕ) :
    Even n ↔ n = 0 ∨ (∃m : ℕ, n = m + 2 ∧ Even m) :=
  by
    apply Iff.intro
     · intro hn
      cases hn with
      | zero         => simp
      | add_two k hk =>
        apply Or.inr
        apply Exists.intro k
        simp [hk]
      intro hor
      cases hor with
      | inl heq => simp [heq, Even.zero]
      | inr hex =>
        cases hex with
        | intro k hand =>
          cases hand with
          | intro heq hk =>
            simp [heq, Even.add_two _ hk]
```

一如既往，策略式证明并不是特别易读，但我们可以看到引入规则和消去式的#[#strong[cases]] 策略在逻辑符号和 #[#strong[Even]] 谓词中都起着重要的作用。#[#strong[simp]] 策略则进行了最后的收尾工作。

Dependently Typed Pattern Matching如果你更喜欢结构化证明，这里有一个对 #[#strong[hn : Even n]] 使用#[#strong[依值类型模式匹配]]的证明版本:

```ocaml
theorem Even_Iff_struct (n : ℕ) :
    Even n ↔ n = 0 ∨ (∃m : ℕ, n = m + 2 ∧ Even m) :=
  Iff.intro
    (assume hn : Even n
     match hn with
     | Even.zero         =>
       show 0 = 0 ∨ _ from
         by simp
     | Even.add_two k hk =>
       show _ ∨ (∃m, k + 2 = m + 2 ∧ Even m) from
         Or.inr (Exists.intro k (by simp [*])))
    (assume hor : n = 0 ∨ (∃m, n = m + 2 ∧ Even m)
```

= 6.6. 更多示例 <section>

```txt
match hor with
| Or.inl heq =>
  show Even n from
    by simp [heq, Even.zero]
| Or.inr hex =>
  match hex with
  | Exists.intro m hand =>
    match hand with
    | And.intro heq hm =>
      show Even n from
        by simp [heq, Even.add_two _ hm])
```

= 6.6 更多示例 <1>

在对归纳谓词有了更深入的了解之后，我们现在可以依次回顾另外四个应用实例。

= 6.6.1 有序列表 <section>

我们的第一个例子是一个检查自然数列表是否按升序排列的谓词:

```ocaml
inductive Sorted : List ℕ → Prop where
  | nil : Sorted []
  | single (x : ℕ) : Sorted [x]
  | two_or_more (x y : ℕ) {zs : List ℕ} (hle : x ≤ y)
      (hsorted : Sorted (y :: zs)) :
    Sorted (x :: y :: zs)
```

该定义捕捉了以下数学直觉:

有序列表的集合被定义为满足下列规则的最小闭集:

+ 列表 #[#strong[\[\]]] 是有序的；
+ 给定一个数字 x，列表 #[#strong[\[x\]]] 是有序的；
+ 给定两个数字 x、y 和一个列表 #[#strong[zs]]，如果 #[#strong[x ≤ y]] 且 #[#strong[y :: zs]] 是有序的，那么 #[#strong[x :: y :: zs]] 是有序的。

通过尝试一些小例子来测试我们的定义总是一个好主意。列表 #[#strong[\[3, 5\]]] 是有序的吗？看起来是的:

```python
theorem Sorted_3_5 :
    Sorted [3, 5] :=
  by
    apply Sorted.two_or_more
     · simp
     · exact Sorted.single _
```

该示例使用了 #[#strong[sorted]] 的两个引入规则。下面是一个更紧凑的证明，使用了证明项:

```python
theorem Sorted_3_5_raw :
    Sorted [3, 5] :=
  Sorted.two_or_more _ _ (by simp) (Sorted.single _)
```

同样的想法可以用来证明 #[#strong[\[7, 9, 9, 11\]]] 是有序的:

```txt
theorem sorted_7_9_9_11 :
    Sorted [7, 9, 9, 11] :=
  Sorted.two_or_more _ _ (by simp)
    (Sorted.two_or_more _ _ (by simp)
       (Sorted.two_or_more _ _ (by simp)
          (Sorted.single _)))
```

相反，我们可以证明某些列表不是有序的。为此，我们需要消去:

```asm
theorem Not_Sorted_17_13 :
    ¬ Sorted [17, 13] :=
  by
    intro h
    cases h with
    | two_or_more _ _ hlet hsorted => simp at hlet
```

从列表 #[#strong[\[17, 13\]]] 是有序的这一假设中，我们提取出不等式 #[#strong[17 ≤ 13]]。#[#strong[cases]] 策略静默地排除了 #[#strong[nil]] 和 #[#strong[single]] 情况，因为它们无法与双元素列表匹配。然后我们调用 #[#strong[simp]] 来利用不可能成立的假设 #[#strong[17 ≤ 13]]。

= 6.6.2 回文 <section>

回文是从左向右读和从右向左读都相同的列表。例如，#[#strong[\[a, b, b, a\]]] 和 #[#strong[\[a, h, a\]]] 都是回文。当且仅当作为参数传递的列表是回文时，以下归纳谓词为 #[#strong[True]]:

```txt
inductive Palindrome {α : Type} : List α → Prop where
  | nil : Palindrome []
  | single (x : α) : Palindrome [x]
```

= 6.6. 更多示例 <2>

```txt
| sandwich (x : α) (xs : List α) (hxs : Palindrome xs)

  Palindrome ([x] ++ xs ++ [x])
```

该定义区分了三种情况:（1）#[#strong[\[\]]] 是回文；（2）对于任何元素 x，单元素列表 #[#strong[\[x\]]]是回文；（3）对于任何元素 x 和任何回文 $[ y _ ( 1 ) , dots.h , y _ ( sans(n) ) ]$ ，列表 $[ x , y _ ( 1 ) , dots.h , y _ ( n ) , x ]$是回文。

回文是归纳谓词大显身手的另一个例子。以下#[#strong[朴素递归定义]]无法工作，因为 #[#strong[\[x\*\* Constructor Pattern\*\*\] ++ xs ++ \[x\]]] 不是一个#[#strong[构造子模式]]，且变量 x 被重复了:

```txt
-- fails
def palindromeRec {α : Type} : List α → Bool
  | []                => true
  | [_]               => true
  | ([x] ++ xs ++ [x]) => palindromeRec xs
  | _                 => false
```

正确的递归定义是可能的，但超出了本指南的范围。

当然，回文的反转也是回文。这是一个很好的练习:

```scala
theorem Palindrome_reverse {α : Type} (xs : List α)
      (hxs : Palindrome xs) :
    Palindrome (reverse xs) :=
  by
    induction hxs with
    | nil                  => exact Palindrome.nil
    | single x             => exact Palindrome.single x
    | sandwich x xs hxs ih =>
      simp [reverse, reverse_append]
      exact Palindrome.sandwich _ _ ih
```

= 非形式地: <section>

Rule Induction证明通过对假设 #[#strong[hxs]] 进行#[#strong[规则归纳]]。

Case #[#strong[Palindrome.nil]]:我们必须证明 #[#strong[Palindrome \(reverse \[\]\)]]。利用 #[#strong[reverse \[\] = \[\]]]，这由 #[#strong[Palindrome.nil]] 得出。

Case #[#strong[Palindrome.single x]]:我们必须证明 #[#strong[Palindrome \(reverse \[x\]\)]]。利用 #[#strong[reverse \[x\] = \[x\]]]，这由 #[#strong[Palindrome.single x]] 得出。Case #[#strong[Palindrome.sandwich x xs hxs]]:在假设 \(#[#strong[hxs]]\) #[#strong[Palindrome xs]] 下，我们必须证明 #[#strong[Palindrome \(reverse \(\[x\] ++ xs ++ \[x\]\)\)]]。归纳假设是 #[#strong[Palindrome \(reverse xs\)]]。通过简化 ，只 需 证 明 #[#strong[Palindrome \(\[x\] ++ reverse xs ++ \[x\]\)]]。根 据#[#strong[Palindrome.sandwich]]，只需证明 #[#strong[Palindrome \(reverse xs\)]]，这正是归纳假设。 □

= 6.6.3 满二叉树 <section>

我们的第三个例子基于第 5.8 节中介绍的二叉树类型。如果二叉树的所有节点Full都有零个或两个子节点，则称该二叉树是满的。这可以编码为一个归纳谓词:

```ocaml
inductive IsFull {α : Type} : Tree α → Prop where
  | nil : IsFull Tree.nil
  | node (a : α) (l r : Tree α)
      (hl : IsFull l) (hr : IsFull r)
      (hiff : l = Tree.nil ↔ r = Tree.nil) :
    IsFull (Tree.node a l r)
```

第一种情况指出空树是满树。第二种情况指出，如果一个非空树有两个本身也是满的子树，且这两个子树要么都是空的，要么都是非空的，那么该树就是满树。这两种情况整齐地遵循了归纳类型的结构，因此重用名称 #[#strong[nil]] 和 #[#strong[node]] 是很自然的。

子节点是空树的节点组成的树是满树。这是一个简单的证明:

```txt
theorem IsFull_singleton {α : Type} (a : α) :
    IsFull (Tree.node a Tree.nil Tree.nil) :=
  by
    apply IsFull.node
     exact IsFull.nil
      exact IsFull.nil
     · rfl
```

满树的一个更有趣的性质是，满树性在#[#strong[镜像操作]]下是保持不变的。我们的第一Rule Induction个证明是通过对 #[#strong[ht : IsFull t]] 进行#[#strong[规则归纳]]:

```txt
theorem IsFull_mirror {α : Type} (t : Tree α)
      (ht : IsFull t) :
    IsFull (mirror t) :=
  by
    induction ht with
    | nil                             => exact
   IsFull.nil
    | node a l r hl hr hiff ih_l ih_r =>
      rw [mirror]
```

= 6.6. 更多示例 <3>

```tcl
apply IsFull.node
 exact ih_r
  exact ih_l
 · simp [mirror_Eq_nil_Iff, *]
```

Structural Induction由于 #[#strong[IsFull]] 的定义遵循了 #[#strong[Tree]] 的定义，因此对树 t 进行#[#strong[结构归纳]]也是合理的:

```txt
theorem IsFull_mirror_struct_induct {α : Type} (t : Tree
    α) :
    IsFull t → IsFull (mirror t) :=
  by
    induction t with
    | nil                 =>
      intro ht
      exact ht
    | node a l r ih_l ih_r =>
      intro ht
      cases ht with
      | node _ _ _ hl hr hiff =>
        rw [mirror]
        apply IsFull.node
         exact ih_r hr
         apply ih_l hl
        · simp [mirror_Eq_nil_Iff, *]
```

这里的关键是对假设 #[#strong[ht : IsFull\(Tree.node a l r\)]] 进行的#[#strong[分类讨论]]。#[#strong[cases]] Tactic#[#strong[策略]]注意到 #[#strong[IsFull.nil]] 引入规则不可能被用来推导出 #[#strong[ht]]，因此它只能产生一种情况，对应于 #[#strong[IsFull.node]]。一如既往，如果你在 Visual Studio Code 中通过移动光标来检查策略式证明，它会更有意义。

= 6.6.4 一阶项 <section>

First-Order Term我们的最后一个例子基于#[#strong[一阶项]]的归纳类型:

```txt
inductive Term (α β : Type) : Type where
  | var : β → Term α β
  | fn : α → List (Term α β) → Term α β
```

一阶项要么是一个变量 x，要么是一个应用于参数列表的函数符号 f: $bold(f) ( t _ ( 1 ) , dots.h ,)$ $t _ ( n )$ ，其中数学变量 $t _ ( 1 ) , . . . , t _ ( n )$ 代表参数，它们本身也是项。因此，sin\(max\(x, y\)\) 是一个一阶项。参数 α 和 β 分别是函数符号和变量的类型。

并非所有项都是合法的。例如，项 $min ( cos ( a ) , cos ( a , b ) )$ 被认为是#[#strong[非良构的]]，因为函数 cos 调用时的参数数量不一致（1 个对比 2 个）。除了 α 和 β，我们还考虑了Arity#[#strong[元数]]，由函数 #[#strong[arity : α → ℕ]] 表示，指示每个函数符号接受多少个参数。例如，二元符号的元数为 2。

#[#strong[WellFormed]] 谓词接着检查给定的项是否仅包含具有指定数量参数的函数符号应用:

```ocaml
inductive WellFormed {α β : Type} (arity : α → ℕ) :
    Term α β → Prop where
  | var (x : β) : WellFormed arity (Term.var x)
  | fn (f : α) (ts : List (Term α β))
      (hargs : ∀t ∈ ts, WellFormed arity t)
      (hlen : length ts = arity f) :
    WellFormed arity (Term.fn f ts)
```

#[#strong[var]] 情况指出变量总是良构的。#[#strong[fn]] 情况检查参数 #[#strong[ts]] 是否递归地良构，并且 #[#strong[ts]]的长度是否等于所讨论函数符号 f 的指定元数。

一阶项的另一个有趣性质是它们是否包含变量。这可以使用归纳谓词轻松检查:

```txt
inductive VariableFree {α β : Type} : Term α β → Prop
   where
  | fn (f : α) (ts : List (Term α β))
      (hargs : ∀t ∈ ts, VariableFree t) :
    VariableFree (Term.fn f ts)
```

variable-free没有对应于 #[#strong[Term.var]] 的引入规则，因为变量永远不是#[#strong[无变量]]的。

= 6.7 归纳中的陷阱 <section>

对归纳谓词调用 #[#strong[induction]] 时需要小心。归纳谓词的参数通常会在归纳过程中演变。这些细节在非形式证明中通常会被一带而过，但证明助手要求我们保持精确。

回想一下偶数的定义:

```ocaml
inductive Even : ℕ → Prop where
  | zero : Even 0
  | add_two : ∀k : ℕ, Even k → Even (k + 2)
```

= 6.7. 归纳中的陷阱 <1>

如果目标的格式为 #[#strong[h : Even n ⊢ P n]]，对 h 应用 #[#strong[induction]] 将产生以下子目标:

```txt
⊢ P 0              k : ℕ, hk : P k ⊢ P (k + 2)
```

这符合预期。

问题出现在 #[#strong[Even]] 的参数不是变量时。在目标 #[#strong[hev : Even \(2 \* n + 1\) ⊢ False]]中对假设 #[#strong[hev]] 应用 #[#strong[induction]] 会失败并报错:

```txt
index in target's type is not a variable (consider
using the `cases` tactic instead)
```

译文:

目标类型中的索引不是变量（考虑改用 #[#strong[\`cases\`]] 策略）

为了解决这个问题，我们需要用变量 m 替换 #[#strong[2 \* n + 1]]，并添加等式 #[#strong[m = 2 \* n + 1]] 作为假设:

```txt
m : 2 * n + 1, hev : Even m ⊢ False
```

这个目标在逻辑上是等价的，但现在 #[#strong[induction]] 会产生两个子目标:

```txt
                                     m n : ℕ, hm : 0 = 2 * n + 1 ⊢ False
m : 2 * n + 1, ih : m = 2 * n + 1 → False, hm : m + 2 = 2 * n + 1 ⊢ False
```

遗憾的是，第二个子目标是不可证明的。问题在于我们想要用 #[#strong[n - 1]] 来实例化归纳假设 #[#strong[ih]] 中的 n，但 n 是不可实例化的。

解决方案是什么？我们需要对 n 进行全称量化，以便能够在归纳假设中实例化它。这可以通过在 #[#strong[induction h]] 之后指定 #[#strong[generalizing n]] 来实现。现在我们得到如下子目标:

```javascript
                                         m n : ℕ, hm : 0 = 2 * n + 1 ⊢ False
m : 2 * n + 1, ih : ∀n, m = 2 * n + 1 → False, hm : m + 2 = 2 * n + 1 ⊢ False
```

现在归纳假设中的变量 n 与目标其余部分中的变量 n 断开了联系，我们可以将归纳假设中的 n 实例化为 #[#strong[n - 1]]。

综上所述，我们得到:

```ocaml
theorem Not_Even_two_mul_add_one (m n : ℕ)
      (hm : m = 2 * n + 1) :
    ¬ Even m :=
  by
    intro h
```

```txt
induction h generalizing n with
| zero            => linarith
| add_two k hk ih =>
  apply ih (n - 1)
  cases n with
  | zero => simp at *
  | succ n' =>
    simp at *
    linarith
```

我们使用定理 #[#strong[Nat.succ\_eq\_add\_one]] 将 #[#strong[Nat.succ n]] 形式的项重写为 #[#strong[n +]] 1，并使用 #[#strong[linarith]] 策略进行简单的算术推理。当我们面对 #[#strong[Nat.succ]] 和加法的混合时，该定理非常有用。

= 6.8 新引入的 Lean 结构总结 <lean>

#[#strong[定理]]

```txt
funext      函数外延性
propext     命题外延性
```

#[#strong[策略]]

```txt
linarith     为线性算术调用过程
```
