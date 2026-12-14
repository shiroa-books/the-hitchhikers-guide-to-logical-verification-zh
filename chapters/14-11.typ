#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "11. 指称语义", is-chapter: true)

Denotational Semantics

现在我们回顾第三种指定编程语言语义的方式:#[#strong[指称语义]]。指称语义直接把程Operational Semantics序的含义指定为一个数学对象。如果#[#strong[操作语义]]对应于一个理想化的解释器，而霍尔逻辑对应于一个理想化的验证器，那么指称语义就对应于一个理想化的编译器:这样的编译器并不把源程序翻译成汇编语言，而是直接翻译成数学。

Concrete Semantics: With Isabelle\/HOL

本章的核心内容紧密仿照#[#strong[《具体语义:Isabelle\/HOL 描述》]]\[23\] 第 11 章。

= 11.1 组合性 <section>

指称语义把每个程序的含义定义为一个数学对象。抽象地说，它可以被看作一个函数


$ ( [ ] : ) & ( ( ) sans(s y n t a x) -> sans(s e m a n t i c s) ) ( ) & ( ( ) sans(c o m p o s i t i o n a l i t y) ) $


指称语义的一个关键性质是#[#strong[组合性]]:复合语句的含义应当根据其组成部分的含义来定义。考虑以下直接定义


$ [ [ sans(S) ] ] = l e f t \{ ( sans(s), sans(t) ) | ( sans(S), sans(s) ) ==> sans(t) r i g h t \} $


它用大步语义（⟹）来给出。

这个定义指定了我们想要的语义，但由于缺乏组合性，它算不上指称语义:复合语句（顺序组合、#[#strong[if]]–#[#strong[then]]–#[#strong[else]] 和 #[#strong[while]]）的含义是直接给出的，并没有使用Denotation其组成部分的#[#strong[指称]]。

完全组合式的定义让我们能够对程序进行等式推理，这通常比使用⟹的引入、消去和反演原理更方便。本质上，我们想要如下形式的结构递归方程:


$ [ sans(S) ; sans(T) ] & = dots.c [ sans(S) ] dots.c [ sans(T) ] dots.c [ sans(i) sans(f) sans(B) sans(t h e n) sans(S) sans(e l s e) sans(T) ] & = dots.c [ sans(S) ] dots.c [ sans(T) ] dots.c [ sans(w h i l e B d o S) ] & = dots.c [ sans(S) ] dots.c $


其中右边除了作为 #[#strong[⟦ ⟧]] 的参数以外，不再出现 S 和 $sans(T) _ ( sans(O) )$

算术表达式的求值函数


$ & sans(e v a l) : underbrace (sans(A E x p))_( "语法" ) -> underbrace ((sans(S t r i n g) -> ZZ) -> ZZ)_( "语义" ) $


满足如下方程:


$ mono(e v a l) ( mono(A E x p . a d d e . e .) ) mono(e n v) = mono(e v a l e . e n v) + mono(e v a l e . e n v) $


它就是一种指称语义，因为 #[#strong[AExp.add e₁ e₂]] 的语义是根据 $bold(e _ ( 1 ))$ 和 $bold(e) _ ( z )$ 的语义来定义的。

指称语义自然适用于算术表达式，也适用于函数式程序。现在我们想为命令式程序给出一种方便的指称语义。由于 #[#strong[while]] 循环不保证终止，我们需要发展一些额外的数学概念，才能表述我们想要的语义。

= 11.2 关系式指称语义 <section>

确定性语言的指称语义通常以前置状态到后置状态的#[#strong[函数]]给出，但#[#strong[关系]]更加一般，也更便于操作。我们将给出一种关系式指称语义。

一个程序的指称语义是类型为 #[#strong[Set \(State × State\)]] 的数学对象。大步语义也使用过关系式方法，它采取类型为 #[#strong[State → State → Prop]] 的谓词形式。这两个类型是同构的，但 #[#strong[Set α]] 被定义为 #[#strong[α → Prop]]，支持许多有用的操作和记法，例如 $0 , u , n , e$ 以及 {… | …}（第 7.7 节）。

我们的语义称为 #[#strong[denote]]，并以 #[#strong[⟦ ⟧]] 作为语法糖。我们从定义的前四个方程开始，把 #[#strong[while]] 留到后面:

```scala
def denote : Stmt → Set (State × State)
  | Stmt.skip             => Id
  | Stmt.assign x a       => {(s, t) | t = s[x ↦ a s]}
  | Stmt.seq S T          => denote S ◯ denote T
  | Stmt.ifThenElse B S T =>
    (denote S ⇃ B) ∪ (denote T ⇃ (fun s ↦ ¬ B s))
```

#[#strong[skip]] 语句被解释为状态上的恒等关系，也就是所有形如 #[#strong[\(s, s\)]] 的元组构成的集合。这捕捉了 #[#strong[skip]] 想要的语义:后状态总是与前状态相同。

赋值的语义是那些第二个分量反映赋值结果的元组所组成的集合。

顺序组合的语义可以优雅地表示为#[#strong[关系组合 ◯]]，它由下列方程定义:


$ bold(r)_(1) circle.tiny bold(r)_(2)= l e f t \{ (bold(a), bold(c)) | exists bold(b),(bold(a), bold(b)) in bold(r)_(1) and (bold(b), bold(c)) in bold(r)_(2) r i g h t \} $


= 11.3. 不动点 <section>

#[#strong[if]]–#[#strong[then]]–#[#strong[else]] 语句的语义由两个分支语义的并集给出，但会根据所处的分支，将其限制为只包含那些第一个分量使布尔条件为真或为假的元组。限制算子定义如下:


$ upright(r) d o w n a r r o w upright(P)= l e f t \{ (upright(a), upright(b)) | (upright(a), upright(b)) in upright(r) and upright(P) upright(a) r i g h t \} $


注意两个退化情形:如果 $sans(P) : = ( sans(T u n) _ ( - ) |-> sans(T r u e) )$ ，则 $bold(r) sans(J) bold(P) = bold(r);$ 如果 $sans(P) : = ()$ $sans(F u n "_") |-> sans(F a l s e)$ ，则 $r or P = v a r n o t h i n g .$ 。

当我们试图定义 #[#strong[while]] 循环的语义时，困难就出现了。我们希望写成

$( v e r b | mono(S t m t "_" w h i l e D o mono(B S)) = > ) ( v e r b ( ( mono(d e n o t e mono(S o d e n o t e)) ( mono(S t m t "_" w h i l e D o mono(B S)) ) ) mono(d o w n a r r o w B) ) ) ( mono(union ( I d d o w n a r r o w ( f u n mono(s) |-> mono("_" B S) ) )) )$

但由于对 #[#strong[Stmt.whileDo B S]] 的递归调用，这个定义不是良基的。我们需要别的东西。我们在右边寻找的是某个满足下列方程的项 X:


$ sans(X) = ( ( sans(d e n o t e S o X) ) sans(J B) ) union ( sans(I d J) ( sans(f u n S) |-> not sans(B s) ) ) $


我们寻找的是数学家所称的#[#strong[不动点]]。接下来四节将构造一个算子 #[#strong[lfp]]，用于计算给定方程的不动点。使用 #[#strong[lfp]]，我们将能够如下定义 #[#strong[while]] 循环的语义:

$& ( v e r b | mono(S t m t "_" w h i l e p o mono(B S)) = > ) & ( mono(l f p) ( sans(f u n mono(X)) |-> ( ( sans(d e n o t e mono(S o mono(X))) ) mono(d o w n a r r o w B) ) ) & ( quad mono(U ( I d d o w n a r r o w ( f u n mono(S)))) |-> mono(mono(B S)) ) )$

= 11.3 不动点 <1>

f 的不动点是方程中 X 的一个解:


$ X = f X $


一般来说，对于某些 f，不动点可能完全不存在。例如，如果 $( sans(f) ) : = op(" sans(N a t) ") . op(" sans(S u c c) ")$ ，那么不存在值 X 使得 $sans(X) = sans(N a t) m a t h b i n ( sans(.) ) sans(S U C C) m a t h b i n ( sans(X) ) _ ( circle.tiny )$ 不动点也可能有多个；例如，如果 $f : = ( f u n)$ $sans(x) |-> sans(x)$ ，那么任意 X 都是 $X = ( tan x |-> x ) X = X$ 的解。在关于 f 的某些条件下，Least Fixpoint Greatest Fixpoint可以保证存在唯一的#[#strong[最小不动点]]和唯一的#[#strong[最大不动点]]。

考虑以下不动点方程，其中 $sans(X) : sans(N) -> sans(P r o p)$


$ sans(X) = ( sans(f u n n) : sans(N) |-> sans(n) = sans(0) or ( exists sans(m) : sans(N) , sans(n) = sans(m) + 2 and sans(X) sans(m) ) ) $


这个方程是具有正确格式的方程经过 β-归约后的变体:


$ sans(X) = overbrace ( ( sans(f u n) ( sans(P) : sans(N) -> sans(P r o p) ) ( sans(n) : sans(N) ) |-> sans(n) = sans(0) sans(v) ( sans(3 m) : sans(N) , sans(n) = sans(m) + 2 and sans(P m) ) ) ) ^ ( sans(f) ) sans(X) $


一个解是 $X : = sans(E v e n)$ ，即刻画偶自然数的谓词。回忆一下，我们证明过反演规则


$ sans(E v e n) sans(n) <-> sans(n) = sans(0) or ( exists sans(m) : sans(N) , sans(n) = sans(m) + 2 and sans(E v e n) sans(m) ) $


见第 6.5 节。结果表明，#[#strong[Even]] 是唯一的不动点。一般而言，最小不动点和最大不动点可能不同。考虑 $sans(X) : sans(N) -> sans(P r o p)$ 上的方程


$ X = ( op(" f u n ") P |-> P ) X $


最小不动点是 $sans(F u n "_" t o) sans(F a l s e)$ ，最大不动点是 $sans(f u n "_" |-> T r u e _ ( c ))$ 。按照约定，我们有$mono(F a l s e) <= mono(T r u e)$ ，因此 $( sans(f u n "_" t r a l s e) ) < ( sans(f u n "_" t r a v e) )$ 。类似地，对于任意有居留元的类型 α，有 $v a r n o t h i n g < mono(O S e t . u n i v) alpha _ ( 0 )$

对于 #[#strong[while]] 循环的语义，X 的类型将是状态之间关系的类型 #[#strong[Set \(State]] $sans(times S t a t e)$ ；而 f 对应于要么多执行一次循环迭代（如果条件 B 为真），要么取恒等关系（如果 B 为假）。

我们应该为 #[#strong[while]] 的语义使用哪个不动点？最大不动点还会允许循环的和发散的执行，而最小不动点只允许有限的（但可能无界的）执行。因此我们选择最小不动点。

= 11.4 单调函数 <section>

我们在上面声称，在关于 f 的某些条件下，最小和最大不动点保证存在。现在Partial Order是时候把这点说得更精确了。令 α 和 β 为任意类型，二者各自配备一个#[#strong[偏序]] $<= _ ( infinity )$ 如Monotone果对所有 a、b 都有 $sans(a) <= sans(b) -> sans(f) sans(a) <= sans(f) sans(b)$ ，则函数 $sans(f) : alpha -> beta$ 是#[#strong[单调]]的。如果 #[#strong[f : Set]] $( frak( a ) ) -> ( sans(S e t) )( frak( a ) )$ 是单调的，那么它具有最小和最大不动点。

集合上的许多操作（例如并集 ∪）、关系上的许多操作（例如组合 ◯），以及函数上的许多操作（例如恒等函数 $( sans(f u n) ) ( sans(x) ) |-> ( sans(x) ) .$ 、常量函数 $tan "_" ->$ #[#strong[k]]、组合 ∘）都是单调的，或会保持单调性。当然，并非所有函数都是单调的。下面是 #[#strong[Set α]] 上的一个非单调函数 f 的例子，其中 ⊆ 是偏序:


$ ( sans(f) ) ~ ( sans(A) ) = ( ( sans(i) )( sans(f) ) ~ ( sans(A) ) = emptyset ~ ( sans(t h e n) ) ~ ( sans(S e t) ) ~ . ( sans(u n i v) ) ~ ( sans(e l) ) ~ ( sans(s e) ) ~ emptyset ) $


如果 α 有居留元，则我们有 $v a r n o t h i n g subset.eq op(" sans(S e t) ") . op(" sans(u n i v) ")$ ，但 $f emptyset = upright(S e t) . upright(u n i v) not subset.eq emptyset = upright(f) . upright(S e t) . upright(u n i v) .$

= 11.5 完备格 <section>

为了给集合（包括关系）定义 #[#strong[lfp]]，我们需要两个操作:子集 $subset.eq : mono(S e t) frak( a ) -> mono(S e t)$ $alpha -> sans(P r o p)$ 和大交 $sans(inter) : sans(S e t) ( sans(S e t) frak( a ) ) -> sans(S e t) frak( a )$ ，后者可定义为


$ inter X = \{ a | forall A , A in X -> a in A \} $


如果 X 是有限集合 $\{ A _ ( 1 ) , dots.h , A _ ( n ) \}$ ，则 $inter X = A_(1) inter dots.c inter A_(n)$

= 11.5. 完备格 <1>

Complete Lattice我们可以更一般地定义 #[#strong[lfp]]，使它不仅适用于集合，也适用于称为#[#strong[完备格]]的代数结构的任意实例。完备格由以下内容组成:

+ 一个类型 α；
+ 一个偏序 #[#strong[≤ : α → α → Prop]]（即一个自反、反对称且传递的二元谓词）；
+ 一个算子 #[#strong[⨅ : Set α → α]]，称为#[#strong[下确界]]。

⨅ 算子满足以下两个条件:

+ #[#strong[⨅ A]] 是 A 的#[#strong[下界]]:对所有 #[#strong[b ∈ A]] 都有 #[#strong[⨅ A ≤ b]]；
+ #[#strong[⨅ A]] 是#[#strong[最大下界]]:对所有满足 #[#strong[∀a, a ∈ A → b ≤ a]] 的 b，都有 $( sans(b) ) <= product ( sans(A) ) _ ( circle.tiny )$

条件 1 和 2 合在一起保证 #[#strong[⨅ A]] 是唯一的最大下界。

$-> mono(S e t) ~ frak( a ) _ ( circle.tiny )$ 注意，#[#strong[⨅ A]] 不一定属于 $sans(A) _ ( 0 )$ 例如，ℝ 上的开区间 \]a, b\[ 的下确界是 a ∈\/ \]a, $b [ ,$ 集合的下确界是最小元素概念的一种推广。

下面是一些完备格的例子:

对所有类型 α，关于 ⊆ 和 ⋂ 的 #[#strong[Set α]]；

关于 → 和 #[#strong[fun A ↦ ∀a ∈ A, a]] 的 #[#strong[Prop]]；

关于 ≤ 和某个合适下确界算子的 #[#strong[ENat := ℕ ∪ {∞}]]；

关于 ≤ 和某个合适下确界算子的 $sans(E R e a l) : = RR union \{ - infinity , infinity \} .$ 。

如果 α 是完备格，那么 $beta -> alpha$ 也是完备格。如果 α 和 β 都是完备格，那么 $alpha times beta$也是完备格。在这两种情形下，≤ 和 ⨅ 都逐分量定义。

下面是一些不是完备格的例子:关于 ≤ 的 ℕ、ℤ、ℚ 和 $RR _ ( Omega )$ 问题在于没有最大元素可以赋给 ⨅ $v a r n o t h i n g _ ( circle.tiny )$ 另一个反例是ERat $t = 0 union \{ - infinity , infinity \}$ , 因为 ⨅ $\{ q | 2 < q times q \} =$ #[#strong[sqrt 2]] 不在 #[#strong[ERat]] 中。

Type Class在 Lean 中，用#[#strong[类型类]]来表示完备格是很自然的:

```txt
class CompleteLattice (α : Type)
  extends PartialOrder α : Type where
  Inf : Set α → α
  Inf_le : ∀A b, b ∈ A → Inf A ≤ b
  le_Inf : ∀A b, (∀a, a ∈ A → b ≤ a) → b ≤ Inf A
```

类型 #[#strong[Set α]] 是该类型类的一个实例:

```txt
instance Set.CompleteLattice {α : Type} :
  CompleteLattice (Set α) :=
  { @Set.PartialOrder α with
    Inf         := fun X ↦ {a | ∀A, A ∈ X → a ∈ A}
    Inf_le      := by aesop
```

```txt
le_Inf      := by aesop }
```

= 11.6 最小不动点 <section>

利用完备格，我们可以定义最小不动点算子:

```txt
lfp f = ⨅ {x | f x ≤ x}
```

在 Lean 中:

```txt
def lfp {α : Type} [CompleteLattice α] (f : α → α) : α
   :=
  CompleteLattice.Inf {a | f a ≤ a}
```

我们在第 6.1 节简要提到过的#[#strong[克纳斯特 – 塔斯基定理]]1 为完备格上的任意单调函数 f 给出以下性质:

#[#strong[lfp f]] 是不动点:#[#strong[lfp f = f \(lfp f\)]]；

#[#strong[lfp f]] 小于任何其他不动点:#[#strong[X = f X → lfp f ≤ X]]。

= 11.7 关系式指称语义（续） <section>

有了 #[#strong[lfp]]，我们就可以兑现承诺，完成 WHILE 程序指称语义的定义:

```ocaml
| Stmt.whileDo B S     =>
  lfp (fun X ↦ ((denote S ◯ X) ⇃ B)
    ∪ (Id ⇃ (fun s ↦ ¬ B s)))
```

为了验证我们的定义，可以证明指称语义和大步语义之间的如下联系:

```txt
theorem denote_Iff_BigStep (S : Stmt) (s t : State) :
    (s, t) ∈ ⟦S⟧ ↔ (S, s) ⟹ t
```

关于证明，我们请读者参阅#[#strong[《具体语义:Isabelle\/HOL 描述》]]\[23\] 第 11 章，或本章配套的演示文件。

= 11.8 在程序等价上的应用 <section>

基于指称语义，我们引入#[#strong[程序等价]]的概念。如果两个程序具有相同的语义，它们就是等价的:

```txt
1https://en.wikipedia.org/wiki/Knaster-Tarski_theorem
```

= 11.8. 在程序等价上的应用 <1>

```txt
def DenoteEquiv (S₁ S₂ : Stmt) : Prop :=
  ⟦S₁⟧ = ⟦S₂⟧
```

我们把 #[#strong[S₁ ~ S₂]] 写作 #[#strong[DenoteEquiv S₁ S₂]] 的缩写。不难看出，~ 是一个等价关系。

如果两个子程序具有相同的语义，程序等价可用于在较大的程序中用一个子程序替换另一个子程序。这通过以下同余规则实现:

```ocaml
theorem DenoteEquiv.seq_congr {S₁ S₂ T₁ T₂ : Stmt}
      (hS : S₁ ~ S₂) (hT : T₁ ~ T₂) :
    S₁; T₁ ~ S₂; T₂ :=
  by
    simp [DenoteEquiv, denote] at *
    simp [*]
```

```ocaml
theorem DenoteEquiv.if_congr {B} {S₁ S₂ T₁ T₂ : Stmt}
      (hS : S₁ ~ S₂) (hT : T₁ ~ T₂) :
    Stmt.ifThenElse B S₁ T₁ ~ Stmt.ifThenElse B S₂ T₂ :=
  by
    simp [DenoteEquiv, denote] at *
    simp [*]
```

```ocaml
theorem DenoteEquiv.while_congr {B} {S₁ S₂ : Stmt}
      (hS : S₁ ~ S₂) :
    Stmt.whileDo B S₁ ~ Stmt.whileDo B S₂ :=
  by
    simp [DenoteEquiv, denote] at *
    simp [*]
```

Congruence Rule#[#strong[同余规则]]是把某个等价关系提升到某些语境上的定理（这里是把 ~ 提升到顺序组合、#[#strong[if]]–#[#strong[then]]–#[#strong[else]] 和 #[#strong[while]] 上）。

注意，指称语义如何通过改写导向简短的证明。鉴于它本来就是为了等式化和组合性而设计的，这并不令人意外。如果我们改用大步语义作为程序等价的基础，这些证明会复杂得多。

现在，我们可以通过等式推理证明简单程序等价:

```ocaml
theorem DenoteEquiv.skip_assign_id {x} :
    Stmt.assign x (fun s ↦ s x) ~ Stmt.skip :=
  by simp [DenoteEquiv, denote, Id]
```

```txt
theorem DenoteEquiv.seq_skip_left {S} :
    Stmt.skip; S ~ S :=
  by simp [DenoteEquiv, denote, Id, comp]
```

```txt
theorem DenoteEquiv.seq_skip_right {S} :
    S; Stmt.skip ~ S :=
  by simp [DenoteEquiv, denote, Id, comp]
```

我们使用 #[#strong[lfp]] 算子定义了 #[#strong[while]] 的语义，但谁知道保证最小不动点存在的单调性是否满足呢？为了消除这种疑虑，我们证明以下定理:

```txt
theorem DenoteEquiv.if_seq_while {B S} :
    Stmt.ifThenElse B (S; Stmt.whileDo B S) Stmt.skip
    ~ Stmt.whileDo B S :=
  by
    simp [DenoteEquiv, denote]
    apply Eq.symm
    apply lfp_eq
    apply Monotone_while_lfp_arg
```

该定理给出了一种方便的方法，用来展开或收缩循环的一次迭代。第二个 #[#strong[apply]]调用定理 #[#strong[lfp\_eq : lfp f = f \(lfp f\)]]，它陈述#[#strong[lfp]] 是一个不动点。

最后一步应用一个定理来说服 Lean:#[#strong[lfp]] 的参数是单调的。该定理的证明相当单调乏味:

```txt
theorem Monotone_while_lfp_arg (S B) :
    Monotone (fun X ↦ ⟦S⟧ ◯ X ⇃ B ∪ Id ⇃ (fun s ↦ ¬ B s
   )) :=
  by
    apply Monotone_union
      apply SorryTheorems.Monotone_restrict
      apply SorryTheorems.Monotone_comp
        exact Monotone_const
        exact Monotone_id
      apply SorryTheorems.Monotone_restrict
      exact Monotone_const
```

= 11.9 基于归纳谓词的更简单方法 <section>

Inductive Predicate Calculus of Inductive Constructions Lean 的#[#strong[归纳谓词]]对应于最小不动点，但它们内建于 Lean 的逻辑（#[#strong[归纳构造演算]]）中，并不使用像 #[#strong[lfp]] 这样的不动点算子。本节大部分内容都用于构造一个 #[#strong[lfp]] 算子。我们是否本可以改用归纳谓词，从而省去这些工作呢？

答案是肯定的。首先，回忆一下，类型 #[#strong[Set \(State × State\)]] 和 #[#strong[State → State → Prop]] 是 Lean 中二元关系的等价表示。因此我们可以构造如下 #[#strong[Awhile]]谓词；它类似于自反传递闭包，但会在给定条件 B 变为假时停止:

```ocaml
inductive Awhile (B : State → Prop)
    (r : Set (State × State)) :
  State → State → Prop
where
  | true {s t u} (hcond : B s) (hbody : (s, t) ∈ r)
      (hrest : Awhile B r t u) :
    Awhile B r s u
  | false {s} (hcond : ¬ B s) :
    Awhile B r s s
```

借助这个算子，指称语义的定义变为

```scala
def denoteAwhile : Stmt → Set (State × State)

  | Stmt.whileDo B S     =>
    {(s, t) | Awhile B (denoteAwhile S) s t}
```

#[#strong[Awhile]] 谓词的引入规则与大步操作语义中的 #[#strong[while]] 规则非常相似。在不同外观的背后，操作语义和指称语义毕竟并没有那么不同。

#[#strong[第四部分]]

#[#strong[数学]]
