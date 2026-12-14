#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "9. 操作语义", is-chapter: true)

Syntax

在本章和接下来的两章中，我们将学习如何使用 Lean 来指定编程语言的#[#strong[语法]]和Semantics Concrete Program#[#strong[语义]]，证明语义的性质，以及对#[#strong[具体程序]]进行推理。

Concrete Semantics: With Isabelle\/HOL

本章深受#[#strong[《具体语义:Isabelle\/HOL 描述》]]\[23\] 第 7 章的启发。

= 9.1 形式语义 <section>

Formal Semantics

ReductionReasoning

#[#strong[形式语义]]允许我们对编程语言以及用该语言编写的单个程序进行#[#strong[归约]]和#[#strong[推理]]。它可以作为已验证的编译器、解释器、验证器、静态分析器、类型检查器等的基础。Formal Proof如果没有#[#strong[形式证明]]，这些工具几乎总是错误的。

以 WebAssembly 为例，这是一种用于网页浏览器的类汇编语言，被设计为 C++和 Rust 等高级语言的可移植编译目标。研究员 Conrad Watt \[27\] 使用 Isabelle\/HOL Proof Assistant Type System#[#strong[证明助手]]形式化了其语义和#[#strong[类型系统]]。他发现了许多问题（粗体为本书作者添加）:

我们实现了 WebAssembly 语言核心执行语义和类型系统的完整 Isabelle Type Soundness机械化。此外，我们针对工作组论文中阐述的#[#strong[类型可靠性]]性质创建了机械化证明。为了完成这一证明，官方 WebAssembly 规范中由我们的证明和建模工作所揭示的#[#strong[若干缺陷]]，需要由规范作者进行修正。在某些情况下，这意味着#[#strong[类型系统最初是不可靠的]]。

我们与工作组成员保持着建设性的对话，在新特性被加入到规范中时对其进行机械化和验证。特别是，WebAssembly 实现与其宿主环境交互的机制在工作组的原始论文中并未进行形式化指定。扩展我们的机械化来对该特性进行建模，#[#strong[揭示了 WebAssembly 规范中的一个缺陷]]，该缺陷破#[#strong[坏了类型系统的可靠性]]。

Watt 的研究只是众多例子之一。证明助手被广泛用于编程语言研究。每年，在Principles of Programming Languages,POPL Formalization#[#strong[编程语言原理]]会议上发表的论文中，有很大一部分都进行了#[#strong[形式化]]。这之所以成为可能，是因为入门起步所需的机制相对较少。这些证明往往包含许多分支情况，这非常适合由计算机来处理。此外，当我们为编程语言扩展更多特性时，证明助手在跟踪需要修改的内容方面极其便利。

= 9.2 一个极简的命令式语言 <section>

我们引入 WHILE1，这是一种具有以下文法的极简命令式语言:

$sans(S) : := & sans(s k i p) & & ( "空操作" ) | & sans(x) := sans(a) & & ( "赋值" ) & | sans(S); sans(S) & & ( "顺序组合" ) & | sans(i f b t h e n S e l s e S) & & ( "条件语句" ) & | sans(w h i l e b d o S) & & (sans(w h i l e "循环"))$

Statement Command Arithmetic Expression其中 S 代表#[#strong[语句]]（也称为#[#strong[命令]]或程序），x 代表程序变量，a 代表#[#strong[算术表达式]]，而Boolean Expression b 代表#[#strong[布尔表达式]]。

在我们的文法中，我们刻意不对算术和布尔表达式的语法进行具体指定。在 Lean中，我们有以下选择:

我们可以使用像第 2.1 节中那样名为 #[#strong[AExp]] 的类型，对于布尔表达式也是如此。

我们可以简单地决定，算术表达式是一个从状态到数字的函数（例如 #[#strong[State → ℕ]]），而布尔表达式是关于状态的谓词（例如 #[#strong[State → Bool]] 或 #[#strong[State]] State #[#strong[→ Prop]]）。状态是从程序变量到值的映射。因此，x + y + 1 将由函数fun s: State ↦ s "x" + s "y" + 1 表示，而 a ≠ b 将由谓词 #[#strong[fun s]] : State ↦ #[#strong[s "a" ≠ s "b"]] 表示。

这两个选项对应于#[#strong[深嵌入]] 和 #[#strong[浅嵌入]]之间的区别。某种语法（表达式、公式、Abstract Syntax Tree程序等）的深嵌入由在证明助手中指定的#[#strong[抽象语法树]]（例如 #[#strong[AExp]]）及其语义（例如#[#strong[eval]]）组成。相比之下，浅嵌入只是重用了逻辑中相应的机制（例如函数和谓词）。

深嵌入允许我们对程序的语法进行推理。浅嵌入更加轻量，因为我们可以直接使用它，而不需要定义语义。浅嵌入本身就是它自己的语义。

Effectful Program

在第 7 章中，我们使用了#[#strong[带作用的程序]]的浅嵌入。在这里，我们将使用程序的深嵌入（我们对此感兴趣并希望仔细研究）以及算术和布尔表达式的浅嵌入（我们对此不那么感兴趣）。下面是我们的 Lean 程序定义:

1喜欢分析首字母缩略词的读者可能会觉得这个很有趣:弱假设命令式语言示例（Weak Hypothetical Imperative Language Example）。

= 9.3. 大步语义 <section>

```ocaml
inductive Stmt : Type where
  | skip      : Stmt
  | assign    : String → (State → ℕ) → Stmt
  | seq       : Stmt → Stmt → Stmt
  | ifThenElse : (State → Prop) → Stmt → Stmt → Stmt
  | whileDo : (State → Prop) → Stmt → Stmt
```

中缀语法 #[#strong[S; T]] 是 #[#strong[Stmt.seq S T]] 的简写。

#[#strong[归纳类型]]的#[#strong[构造子]]与 WHILE 文法规则之间的对应关系应该是显而易见的。变量由字符串表示。类型 #[#strong[State]] 被定义为 #[#strong[String → ℕ]]，即从变量名到值的映射。为简单起见，我们的程序变量都属于自然数类型，并且所有可能的变量名在状态中均存在且被赋予了一个值。

以下这个小程序展示了深嵌入的 WHILE 语法（及其浅嵌入的方面）:

```ocaml
def sillyLoop : Stmt :=
  Stmt.whileDo (fun s ↦ s "x" > s "y")
    (Stmt.skip;
     Stmt.assign "x" (fun s ↦ s "x" - 1))
```

= 9.3 大步语义 <1>

Operational Semantics Interpreter Big-Step Semantics Small-Step Semantics#[#strong[操作语义]]对应于一个理想化的#[#strong[解释器]]。它有两种主要变体:#[#strong[大步语义]] 和 #[#strong[小步语义]]。我们将首先为我们的 WHILE 语言给出大步语义。

在大步操作语义（也称为#[#strong[自然语义]]）中，#[#strong[判断]]的形式为 #[#strong[\(S, s\) ⟹ t]]，并且具有以下直观的解释:

从状态 s 开始，执行 S 可能会在状态 t 中终止。

对于像 WHILE 这样的#[#strong[确定性语言]]，由于程序总是只有唯一的结果，因此「可能终止」与「必定终止」（或「终止」）含义相同。

根据 WHILE 程序的定义，状态 s 是一个类型为 #[#strong[String → ℕ]] 的函数。下面是一个判断示例:


$ (x := x + y ; y := 0, [x |-> 3, y |-> 5]) ==> [x |-> 8, y |-> 6] $


我们使用#[#strong[非形式记法 \[x ↦ 3, y ↦ 5\]]] 来表示函数 #[#strong[fun v ↦ if v = "x" then 3 else if v = "y" then 5 else 0]]，对于 #[#strong[\[x ↦ 8, y ↦ 0\]]] 也是类似。直观上，该判断成立。

rivation RuleFormal System指定这种语义的传统方法是通过一个#[#strong[推导规则]]的#[#strong[形式系统]]，其风格类似于第 1.3 和 4.6 节Typing Rule中介绍的#[#strong[类型规则]]。下面给出了大步语义判断的推导规则。这些规则可以被看作是WHILE 程序的理想化解释器。


$ overline((upright(s)upright(k i p),upright(s)) ==> upright(s))^(upright(S)upright(k i p)) $



$ (x:=a, s) ==> upright(s)[x |-> a s] $



$ frac((sans(S), sans(s)) ==> sans(t) quad (sans(T), sans(t)) ==> sans(u), (sans(S); sans(T), sans(s)) ==> sans(u)) sans(S) sans(t) sans(Q) $



$ frac((sans(S), sans(s)) ==> sans(t), (sans(i) sans(f) sans(b) sans(t) sans(h e n) sans(S) sans(e) sans(l) sans(s e) sans(T), sans(s)) ==> sans(t)) sans(l) sans(t) - sans(T) sans(R) sans(u) sans(t) $



$ frac((sans(T), sans(s)) ==> sans(t), (sans(i f) sans(b) sans(t h e n) sans(s) sans(e) sans(l) sans(s) sans(e) sans(T), sans(s)) ==> sans(t)) sans(I F) - sans(F A L S E) "若" sans(b) sans(s) "为" sans(f) sans(a) sans(l) sans(s) sans(e) $



$ frac(( sans(S"," s) ) ==> sans(t) quad ( sans(w h i l e b d o S "," t) ) ==> sans(u) quad sans(W H L E-T R U E) quad sans("若" b s "为" sans(t r u e)) overline(( ( sans(w h i l e b d o S "," s) ) ==> sans(u) )) overline(( ( sans(w h i l e b d o S "," s) ) ==> sans(s) )) quad sans(W H L E-F A L E) quad sans("若" b s "为" sans(f a l s e)), ?) $


在这些规则中，#[#strong[a s]] 表示算术表达式 a 在状态 s 下的值，对于 #[#strong[b s]] 也是类似。此外，语法 $s [ x |-> sans(n) ]$ 表示与 s 完全相同的状态，除了它将变量 x 映射到 $sans(n) _ ( circle.tiny )$ 其形式化表示为:


$ ( sans(s) ) [ ( sans(x) ) |-> ( sans(n) ) ] = ( ( sans(f u n) ) ( sans(v) ) |-> ( sans(i) )( sans(f) ) ( sans(v) ) = ( sans(x) ) ( sans(t h e n) ) ( sans(n) ) ( sans(e l s e) ) ( sans(s) ) ( sans(v) ) ) $


此语法由 #[#strong[LoVelib]] 提供。

最复杂的规则无疑是 While-True。直观上，它可以理解为:

假设条件 b 在状态 s 下为真。如果 \(1\) 在状态 s 下执行 S 转为状态 t，并且 \(2\) 从状态 t 开始执行 #[#strong[while b do S]] 转为状态 u，那么在状态 s 下执行 #[#strong[while b do S]] 将转为状态 u。

Loop Unrolling另一种思考 While-True 的方式是将其视为#[#strong[循环展开]]。如果循环条件为真，#[#strong[while]] Compound Statement Premise #[#strong[b do S]] 就等价于#[#strong[复合语句 S; while b do S]]。While-True 的两个#[#strong[前提]]对应于 #[#strong[S;]] Instance #[#strong[while b do S]] 的 Seq 规则#[#strong[实例]]的两个前提。

作为练习，让我们推导上面的示例判断。令 $s := [x |-> 3, y |-> 5], t := [x$ $|-> 8 , y |-> 5 ]$ 以及 $sans(u) := [ x |-> 8, y |-> 0 ]$ 。然后我们有:


$ frac(overline(upright(A S S I N)), (x:x+y,s) ==> t) quad x r i g h t a r r o w (upright(A S S I N)) quad overline(upright(A S S I N)) quad overline(upright(A S S I N)) quad overline(upright(A S S I N)) quad overline(upright(A S S I N)) quad overline(upright(A S S I N)) quad overline(upright(A S S I N)) quad overline(upright(A S S I N)) quad overline(upright(A S S I N)) quad overline(upright(A S S I N)) quad overline dots $


推导规则可以直观地进行阅读。考虑 Seq:

= 9.3. 大步语义 <2>

如果 \(1\) 在状态 s 下执行 S 转为状态 t，且 \(2\) 在状态 t 下执行 T 转为状态 u，那么在状态 s 下执行顺序组合 #[#strong[S; T]] 将转为状态 u。

条件 \(1\) 和 \(2\) 对应于 Seq 的两个前提。

Inductive Predicate Introduction Rule在 Lean 中，大步语义判断由一个#[#strong[归纳谓词]]表示，其#[#strong[引入规则]]与上述推导规则紧密对应:

```ocaml
inductive BigStep : Stmt × State → State → Prop where
  | skip (s) :
    BigStep (Stmt.skip, s) s
  | assign (x a s) :
    BigStep (Stmt.assign x a, s) s[x ↦ a s]
  | seq (S T s t u) (hS : BigStep (S, s) t)
      (hT : BigStep (T, t) u) :
    BigStep (S; T, s) u
  | if_true (B S T s t) (hcond : B s)
      (hbody : BigStep (S, s) t) :
    BigStep (Stmt.ifThenElse B S T, s) t
  | if_false (B S T s t) (hcond : ¬ B s)
      (hbody : BigStep (T, s) t) :
    BigStep (Stmt.ifThenElse B S T, s) t
  | while_true (B S s t u) (hcond : B s)
      (hbody : BigStep (S, s) t)
      (hrest : BigStep (Stmt.whileDo B S, t) u) :
    BigStep (Stmt.whileDo B S, s) u
  while_false (B S s) (hcond : ¬ B s) :
    BigStep (Stmt.whileDo B S, s) s
```

使用归纳谓词而非#[#strong[递归函数]]使我们能够应对#[#strong[不终止]]（发散的 #[#strong[while]]），以及对于Nondeterminism比 WHILE 更丰富的语言，能够应对#[#strong[非确定性]]。它可以说还提供了更美观的语法，更接近科学文献中传统使用的判断规则。如果我们转而尝试使用如下的递归定义:

```txt
def eval : Stmt → State → State
  | Stmt.skip,             s => s
  | Stmt.assign x a,      s => s[x ↦ a s]
  | Stmt.ifThenElse b S T, s =>
    if b s then eval S s else eval T s
  | S; T,                 s => eval T (eval S s)
  | Stmt.whileDo b S,     s =>
```

```scala
 if b s then eval (Stmt.whileDo b S) (eval S s) else
s
```

我们将面临情况 #[#strong[Stmt.whileDo]] 的不终止问题。事实上，由于程序 #[#strong[Stmt.whileDo \(fun \_ ↦ True\) Stmt.skip]] 会无限循环，尝试使用 #[#strong[eval]] 对其求值将永远不会返回。

有了大步语义，我们就可以对诸如第 9.2 节中定义的具体程序进行推理，并证明如下的定理:

```txt
theorem sillyLoop_from_1_BigStep :
    (sillyLoop, (fun _ ↦ 0)["x" ↦ 1]) ⟹ (fun _ ↦ 0)
   :=
  by
    rw [sillyLoop]
    apply BigStep.while_true
     · simp
      apply BigStep.seq
       · apply BigStep.skip
       · apply BigStep.assign
     · simp
      apply BigStep.while_false
      simp
```

= 9.4 大步语义的性质 <section>

大步语义允许我们对具体程序进行推理，证明将最终状态与初始状态联系起来Determinism的定理。同样重要的是，它允许我们证明编程语言的性质，例如#[#strong[确定性]]和不终止。

我们从确定性开始。这看起来像是一个平凡的性质，但很容易因为写错规则而引入非确定性。例如，在赋值规则中，如果我们将 x 误写为 y 得到 #[#strong[BigStep \(]]$sans(S t m t "_" a s s i g n times a "," s ( s [ y |-> a s ] ))$ ，我们就可以利用该规则来随意修改任何变量 $y _ ( circle.tiny )$ 换句话说，程序的执行可能会随机修改任何变量。因此，让我们验证一下我们的 WHILE 语言确实是确定性的:

```txt
theorem BigStep_deterministic {Ss l r} (hl : Ss ⟹ l)
     (hr : Ss ⟹ r) :
   l = r
```

Lean 证明位于与本章相应的演示文件中。由于技术原因，偶对 #[#strong[\(S, s\)]] 由单个变量 #[#strong[Ss]] 表示。我们在此仅提供一个非形式证明的简述:

```txt
                         Rule Induction
证明通过对 (S, s) ⟹ l 进行规则归纳来完成。
```

= 9.4. 大步语义的性质 <1>

情况 Skip:要使 $( upright(s k i p) , sans(s) ) ==> sans(t)$ 成立，我们需要 $l = s _ ( 0 )$ 类似地，通过对 $( upright(s k i p) , upright(s) ) ==> upright(r)$ 进行分类讨论，我们得到 $bold(r) = bold(s) _ ( 0 )$ 因此， $bold(l) = bold(r) _ ( 0 )$情况 Assign:与 Skip 类似。

情况 Seq:我们有假设 $( sans(S) , sans(s) ) ==> sans(t) , ( sans(T) , sans(t) ) ==> sans(l) , ( sans(S) , sans(s) ) ==> sans(t) ^ ( ' )$和 $( sans(T) , sans(t) ^ ( ' ) ) ==> sans(r)$ ，以及归纳假设 $forall bold(r), (5, s) ==> bold(r) -> bold(t) = bold(r)$ 和 #[#strong[∀r,]] $( top , upright(t) ) ==> upright(r) -> upright(l) = upright(r) _ ( 0 )$ 由第一个归纳假设以及 $( sans(s) , sans(s) ) ==> sans(t) ^ ( ' )$ ，我们推导出 $t = t ^ ( ' ) circle.tiny$ 由第二个归纳假设以及 $( sans(T) , sans(t) ^ ( ' ) ) ==> sans(r)$ ，我们推导出 $bold(l) = bold(r) _ ( 0 )$情况 If-True:由于 b s 为真， $( sans(i f b t h e n S e l s e T "," s) ) ==> bold(r)$ 只能是通过 If-True 推导出来的，因此 $( sans(S) , sans(s) ) ==> sans(r) _ ( circle.tiny )$ 归纳假设为 $forall bold(r) , ( sans(s) , sans(s))$ $bold(Gamma) ==> bold(r) -> bold(l) = bold(r)_(0)$ 我们可以将 $( sans(S) , sans(s) ) ==> sans(r)$ 应用于其上以得到 $bold(l) = bold(r) _ ( 0 )$

情况 If-False:与 If-True 类似。

情况 While-True:与 Seq 类似。

情况 While-False:与 Skip 类似。

鉴于 WHILE 语言是确定性的，对于大步语义，其#[#strong[终止性]]将等同于以下性质:

```txt
theorem BigStep_terminates {S s} :
    ∃t, (S, s) ⟹ t
```

该性质意味着，对于每一个语句 S 和状态 s，都存在一个状态 t，使得从 s 开始执行 S 可能会在 t 中终止。因为 WHILE 是确定性的，「可能终止」与「必定终止」含义相同。

然而，这一性质并不成立。

在对归纳谓词进行推理时，通常使用#[#strong[反转规则]]（第 6.5 节）会很方便。因此，我们证明了以下规则:

```txt
@[simp] theorem BigStep_skip_Iff {s t} :
    (Stmt.skip, s) ⟹ t ↔ t = s
```

```txt
@[simp] theorem BigStep_assign_Iff {x a s t} :
    (Stmt.assign x a, s) ⟹ t ↔ t = s[x ↦ a s]
```

```txt
@[simp] theorem BigStep_seq_Iff {S T s u} :
    (S; T, s) ⟹ u ↔ (∃t, (S, s) ⟹ t ∧ (T, t) ⟹ u)
```

```txt
@[simp] theorem BigStep_if_Iff {B S T s t} :
    (Stmt.ifThenElse B S T, s) ⟹ t ↔
    (B s ∧ (S, s) ⟹ t) ∨ (¬ B s ∧ (T, s) ⟹ t)
```

```txt
theorem BigStep_while_Iff {B S s u} :
    (Stmt.whileDo B S, s) ⟹ u ↔
    (B s ∧ ∃t, (S, s) ⟹ t ∧ (Stmt.whileDo B S, t) ⟹
   u)
    ∨ (¬ B s ∧ u = s)

@[simp] theorem BigStep_while_true_Iff {B S s u}
      (hcond : B s) :
    (Stmt.whileDo B S, s) ⟹ u ↔
    (∃t, (S, s) ⟹ t ∧ (Stmt.whileDo B S, t) ⟹ u)

@[simp] theorem BigStep_while_false_Iff {B S s t}
      (hcond : ¬ B s) :
    (Stmt.whileDo B S, s) ⟹ t ↔ t = s
```

我们将这些规则添加到 #[#strong[simp]] 集合中，但 #[#strong[BigStep\_while\_Iff]] 除外，因为它会导致 #[#strong[simp]] 陷入死循环。

= 9.5 小步语义 <section>

大步语义的一个局限性在于，它不能让我们对#[#strong[中间状态]]进行推理。从判断 #[#strong[\(S, s]] Multithreaded Program#[#strong[\) ⟹ t]] 中，我们能看到的只有初始状态 s 和最终状态 t。这对于推理#[#strong[多线程程序]]来说过于粗粒度了，因为在多线程程序中，若干个进程可能会相互影响彼此的中间状态。此外，对于非确定性语言，大步语义没有提供表达终止性的通用方法:判断指示的是一种可能性（在状态 s 下执行 #[#strong[S 可能]]会转为状态 t），而非必然性。

小步操作语义提供了更精细的视角。#[#strong[迁移谓词 ⇒]] 的类型为 $mono(S t m t times S t a t e ->)$ #[#strong[Stmt × State →]] Prop。直观上， $( sans(S) , sans(s) ) => ( sans(T) , sans(t) )$ 意味着在状态 s 下执行程序S 的一步，留下待执行 of 的程序 T 在状态 t。如果已经没有任何可执行的内容，我们则放置 #[#strong[skip]]。

Execution一次#[#strong[执行]]是一个由「小」⇒ 步骤组成的有限或无限链 $( sans(S) _ ( 0 ) , sans(S) _ ( 0 ) ) => ( sans(S) _ ( 1 ) , sans(S) _ ( 1 ) ) =>$ Configuration ⋯。偶对 #[#strong[\(S, s\)]] 被称为#[#strong[配置]]；如果对于任何 #[#strong[\(T, t\)]] 都无法进行形如 $( sans(S) , sans(s) ) => ()$ Final #[#strong[T, t\)]] 的迁移，则称该配置是#[#strong[终态]]的。一个执行的示例如下:

$& ( ) & ( ( x : = x + y ; y : = 0 , [ x |-> 3 , y |-> 5 ] ) ) & ( ) & ( => ( sans(s k i p) ; y : = 0 , [ x |-> 8 , y |-> 5 ] ) ) & ( ) & ( => ( y : = 0 , [ x |-> 8 , y |-> 5 ] ) ) & ( ) & ( => ( sans(s k i p) , [ x |-> 8 , y |-> 6 ] ) )$

```txt
                                       Assign
       (x := a, s) ⇒ (skip, s[x ↦ a s])
             (S, s) ⇒ (S', s')
                                  Seq-Step
           (S; T, s) ⇒ (S'; T, s')
                                 Seq-Skip
            (skip; T, s) ⇒ (T, s)
                                If-True 若 b s 为 true
 (if b then S else T, s) ⇒ (S, s)
                                If-False 若 b s 为 false
(if b then S else T, s) ⇒ (T, s)
                                                      While WHILE
```

= 9.5. 小步语义 <1>

如果类比计算机处理器，配置 #[#strong[\(S, s\)]] 中的 S 部分可以被看作是#[#strong[程序计数器]]，它指示下一步应该执行哪些指令。程序的逐步执行类似于在调试器中运行程序，并在每一步都设有一个断点。

有效的小步判断由推导规则给出:

```txt
(while b do S, s) ⇒ (if b then (S; while b do S) else skip, s)
```

这些规则令人联想到第 6.1.2 节中的网球比赛转移系统。那个系统同样刻画了小步转移:从 0 – 0 到 #[#strong[15]] – 0，再到 #[#strong[15]] – #[#strong[15]]，依此类推。

与大步语义不同，小步语义中没有针对 #[#strong[skip]] 的规则。这是因为形如 #[#strong[\(skip, s\)]] Configuration的#[#strong[配置]]被视为最终配置；#[#strong[skip]] 被理解为执行平凡的语句。通过检视这些规则，我们可以确信:一个配置是最终配置，当且仅当其第一个分量为 #[#strong[skip]]。

关于顺序复合 #[#strong[S; T]]，有两条规则。第一条规则在 S 尚能继续执行时适用；若 S已是 #[#strong[skip]]，则无法继续推进，此时第二条规则适用。

针对 #[#strong[if]] 的规则检验条件 b 的真值，并据此将 #[#strong[then]] 分支或 #[#strong[else]] 分支作为后续待执行的计算。

对于 #[#strong[while]] 循环，只有一条无条件规则，它展开循环的一次迭代，引入一条 #[#strong[if]]语句。随后由 If-True 和 If-False 规则处理该 #[#strong[if]]。在 If-True 的情形下，最终会再次抵达 #[#strong[while]] 循环，从而可以无限持续下去。

在 Lean 中，小步语义的规定如下:

```txt
inductive SmallStep : Stmt × State → Stmt × State →
   Prop where
  | assign (x a s) :
    SmallStep (Stmt.assign x a, s) (Stmt.skip, s[x ↦ a
   s])
  | seq_step (S S' T s s') (hS : SmallStep (S, s) (S',
   s')) :
```

```txt
  SmallStep (S; T, s) (S'; T, s')
| seq_skip (T s) :
  SmallStep (Stmt.skip; T, s) (T, s)
| if_true (B S T s) (hcond : B s) :
  SmallStep (Stmt.ifThenElse B S T, s) (S, s)
| if_false (B S T s) (hcond : ¬ B s) :
  SmallStep (Stmt.ifThenElse B S T, s) (T, s)
whileDo (B S s) :
  SmallStep (Stmt.whileDo B S, s)
    (Stmt.ifThenElse B (S; Stmt.whileDo B S) Stmt.skip
 , s)
```

基于小步语义，我们可以#[#strong[定义]]大步语义如下:

```txt
(S, s) ⟹ t 当且仅当 (S, s) ⇒* (skip, t)
```

其中 #[#strong[p\*]] 表示二元谓词 p 的#[#strong[自反传递闭包]]（#[#strong[RTC]]）。另一方面，若我们已经定义了大步语义，则可以#[#strong[证明]]上述等价定理，以#[#strong[验证]]我们的定义。

小步语义的主要缺点在于，我们现在需要同时使用两个谓词 ⇒ 与 #[#strong[⇒\*]]，其推导规则与证明相较于大步语义更为繁琐。下面的例子清晰地说明了这一点:该例子需要对每个小步都应用定理

```txt
RTC.head : ?R ?a ?b → RTC ?R ?b ?c → RTC ?R ?a ?c
```

每一步小步均须如此:

```txt
theorem sillyLoop_from_1_SmallStep :
    (sillyLoop, (fun _ ↦ 0)["x" ↦ 1]) ⇒*
    (Stmt.skip, (fun _ ↦ 0)) :=
  by
    rw [sillyLoop]
    apply RTC.head
      apply SmallStep.whileDo
       apply RTC.head
        apply SmallStep.if_true
        aesop
        apply RTC.head
         apply SmallStep.seq_step
          apply SmallStep.seq_skip
          apply RTC.head
           · apply SmallStep.seq_step
```

```python
theorem SmallStep_skip {S s t} :
    ¬ ((Stmt.skip, s) ⇒ (S, t))

@[simp] theorem SmallStep_seq_Iff {S T s Ut} :
```

```txt
apply SmallStep.assign
apply RTC.head
  apply SmallStep.seq_skip
  apply RTC.head
    apply SmallStep.whileDo
    apply RTC.head
      apply SmallStep.if_false
      simp
     simp
      apply RTC.refl
```

= 9.6. 小步语义的性质 <section>

= 9.6 小步语义的性质 <1>

我们可以证明，配置 #[#strong[\(S, s\)]] 是最终配置，当且仅当 $S = sin p$ 。这保证了我们没有遗漏任何推导规则，从而小步语义不会卡死。定理表述如下:

```txt
theorem SmallStep_final (S s) :
    (¬ ∃T t, (S, s) ⇒ (T, t)) ↔ S = Stmt.skip
```

证明对 S 进行结构归纳。

与大步语义类似，小步语义同样是确定性的:

```txt
theorem SmallStep_deterministic {Ss Ll Rr}
      (hl : Ss ⇒ Ll) (hr : Ss ⇒ Rr) :
    Ll = Rr
```

证明对 #[#strong[hl]] 或 #[#strong[hr]] 进行规则归纳。

Terminate对于小步语义，若从配置 $( sans(S) _ ( circle.tiny ) , sans(s) _ ( circle.tiny ) )$ 出发的所有执行均有限，则称其终止:\($S _ ( 0 ) , s _ ( 0 ) => ( S _ ( 1 ) , s _ ( 1 ) ) => dots.c => ( S _ ( n ) , s _ ( n ) ) _ ( 0 )$ 。若存在无限链 $( sans(S) _ ( 0 ) , sans(S) _ ( 0 ) ) => ( sans(S) _ ( 1 ) , sans(S) _ ( 1 ) )$ Non-Terminate $=> dots.c$ ，则称其#[#strong[非终止]]。整个编程语言在所有配置均终止时才是终止的。取 #[#strong[S₀ := Stmt.whileDo \(fun \_ ↦ True\) Stmt.skip]] 可以轻易说明 WHILE 语言是非终止的:对任意 $S _ ( circle.tiny )$ ，有


$ ( sans(S) _ ( circle.tiny ) , sans(S) _ ( circle.tiny ) ) => ( sans(S) _ ( circle.tiny ) , sans(S) _ ( circle.tiny ) ) => ( sans(S) _ ( circle.tiny ) , sans(S) _ ( circle.tiny ) ) => dots.c $


Inversion Rule我们可以为小步语义定义#[#strong[反转规则]]，例如:


$ & (sans(S) ; sans(T), sans(s)) => sans(U t) <-> & ( exists sans(S)' sans(t), (sans(S), sans(s)) => (sans(S)', sans(t)) and sans(U t) = (sans(S)' ; sans(T), sans(t))) & or (sans(S) = sans(S) sans(t) sans(m) sans(t) . sans(s) sans(k) sans(i) sans(p) and sans(U t) = (sans(T), sans(s))) $



$ ( sans(sans(sans(sans(sans(sans(sans(sans(sans(sans(sans(sans(sans(sans(sans(sans(sans(sans(sans(sans(sans(sans(sans(sans(sans(m a t h s f sans(sans(sans(sans(m a t h s f sans(sans(m a t h s f sans(m a t h))))))))))))))))))))))))))))))))) $


更根本的结果是大步语义与小步语义之间的等价性:


$ ( mono(t h e o r e m ~ B i g S t e p "_" I f f "_" R T C "_" S m a l l S t e p ~ ( S s ~ t ) ~ :) ) ( sans(S s) ==> sans(t) <-> sans(S s) => s t a r quad ( mono(S t m t "_" s k i p "_" t) ) ) $


回顾一下，#[#strong[⇒\*]] 表示小步谓词 ⇒ 的#[#strong[自反传递闭包]]。该定理的证明超出了本课程Concrete Semantics: With Isabelle\/HOL的范围，详见#[#strong[《具体语义:Isabelle\/HOL 描述》]]\[23\] 第 7 章，或本章的演示文件。
