#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "霍尔逻辑", is-chapter: true)

Operational Semantics

Interpreter Hoare Logic

Verifier

若#[#strong[操作语义]]对应于一个理想化的#[#strong[解释器]]，则#[#strong[霍尔逻辑]]对应于一个理想化的#[#strong[验证器]]。霍尔逻辑可以用于指定编程语言的语义，但更适合对具体程序进行推理并证明其正确性。它以其发明者 Charles Antony Richard（Tony）Hoare 的名字命名。霍尔逻辑Axiomatic Semantics也被称为#[#strong[公理语义]]。

Concrete Semantics: With Isabelle\/HOL

本章深受#[#strong[《具体语义:Isabelle\/HOL 描述》]]\[23\]\[23\] 第 12 章的启发。

= 10.1 霍尔三元组 <section>

Derivation Rule

霍尔逻辑是一套基于#[#strong[推导规则]]的推理框架，它以机械的方式来推导有效正确的公式。它允许我们直接对程序的语法进行推理，而无需关心其操作语义。该方法的「机械性」体现在推导规则的适用性可以被轻松验证。

首先，我们会抽象地介绍霍尔逻辑，不涉及 Lean 的具体实现。其次，我们将看Judgment Hoare Triple到如何在 Lean 中嵌入霍尔逻辑的#[#strong[判断]]。霍尔逻辑的基本判断称为#[#strong[霍尔三元组]]，其形式为#[#strong[{P} S {Q}]] ，其中 S 是一条 WHILE 语句，P 与 Q 是关于程序变量的逻辑公式。目前，我们将这些公式视为由熟悉的联结词和量词构建的语法对象。霍尔三元组的含义如下:

Precondition Postcondition若#[#strong[前置条件 P]] 在 S 执行前为真，且执行正常终止，则#[#strong[后置条件 Q]] 在终止时为真。

Partial Correctness

这是一个#[#strong[部分正确性]]陈述:程序在#[#strong[正常终止时]]是正确的；否则，程序的行为可以是任意的。对于 WHILE 程序而言，不能正常终止的唯一方式是进入无限循环。对于其他编程语言，无限递归和运行时错误（如除以零）也可能导致发散或异常终止。

直觉上，下列所有霍尔三元组都应当是有效的:


$ \{ mono(T r u e) \} sans(b) : = 4 \{ sans(b) = 4 \} quad & \{ mono(a) = 2 \} sans(b) : = 2 * mono(a) \{ mono(a) = 2 and sans(b) = 4 \} quad & \{ sans(b) >= 5 \} sans(b) : = sans(b) + 1 \{ sans(b) >= 6 \} quad & \{ mono(F a l s e) \} quad sans(s k i p) \{ sans(b) = 1 sans(0) \} quad & \{ mono(T r u e) \} quad sans(w h i l e) quad mono(i) != 1 sans(0) quad sans(d o) quad mono(i) : = mono(i) + 1 \{ mono(i) = 1 sans(0) \} quad & $


前三个霍尔三元组是相当自然的。第四个三元组#[#strong[空洞地]]为真，因为前置条件 #[#strong[False]]永远不可能被满足。在霍尔三元组的定义中，当前置条件为假时，整个三元组自动为真。这个三元组等价于 $sans(F a l s e) -> sans(b) = 1 0$ ，对任何 b 的值都成立。对于第五个三元组，虽然无法保证程序一定会退出循环，但如果确实退出了，那么循环条件在退出时必然为假，因此我们能得到所需的后置条件 #[#strong[i = 10]]。

现在来看一些特别有趣的三元组:


$ ( ) & ( ( ) \{ sans(F a l s e) \} sans(S) \{ sans(T r u e) \} ) ( ) & ( ( ) \{ sans(F a l s e) \} sans(S) \{ sans(F a l s e) \} ) ( ) & ( ( ) \{ sans(T r u e) \} sans(S) \{ sans(T r u e) \} ) ( ) & ( ( ) \{ sans(T r u e) \} sans(S) \{ sans(F a l s e) \} ) $


前两个三元组对任意语句 S 均为真（因而没有实质意义）:前置条件永远不满足，故任何后置条件均空真成立。第三个三元组同样永远为真，与 S 无关。第四个三元组在 S 永不终止时为真（例如 #[#strong[S := while True do skip]]）；否则为假。

= 10.2 霍尔规则 <section>

下面我们给出一套完整的推导规则，用于对 WHILE 程序进行推理:


$ ( frac(overline(( ( sans(P) ) e n s p a c e sans(s k i p) e n s p a c e sans(f P) ) )( overline(( ( sans(P) ) e n s p a c e sans(s k i p) e n s p a c e sans(f P) ) )) sans(S K I P) ( frac(overline(( ( sans(Q [ a / x ] ) e n s p a c e sans(x) e n s p a c e sans(: =) e n s p a c e sans(a) e n s p a c e ( sans(Q) ) ) e n d o )), ?)), ?)) $



$ frac(( sans(P) ^ ( ' ) -> sans(P) ) & ( ( ) ) & ( ( sans(P) ) sans(S) ( sans(Q) ) ) & ( ( ) ) & ( sans(Q) -> sans(Q) ^ ( ' ) ) ( quad ) & ( ( ) ) & ( ( sans(P) ^ ( ' ) ) sans(S) ( sans(Q) ^ ( ' ) ) ) & ( ( ) ) & ( ), sans(C o N S E Q)) $


在 Assign 规则中，表达式 $sans(Q) [ sans(a) / sans(x) ]$ 表示将条件 Q 中所有出现的 x 替换为 a 后所得的条件。该规则有时也以如下方式呈现:


$ overline( ( ( sans(Q[a]) ) times := sans(a) ( sans(Q[x]) ) ) sans(A S S 1 6 N)) $


其中 #[#strong[\[x\]]] 提取出 Q 中所有 x 出现的位置。

Assign 规则也许看起来反直觉，因为它是逆向工作的:从后置条件出发，计算前置条件。尽管如此，它正确地捕捉了赋值语句的语义，如下所示:


$ \{ theta = theta \} times := theta \{ x = theta \} quad & \{ theta = theta and y = 5 \} times := theta \{ x = theta and y = 5 \} quad & \{ x + 1 >= 5 \} times := x + 1 \{ x >= 5 \} quad & $


利用基本算术，我们可以化简计算得到的前置条件；例如， $Theta = 0$ 等价于 #[#strong[True]]，$x + 1 >= 5$ 等价于 $X >= 4 _ ( 0 )$

Seq 规则要求我们提出一个中间条件 R，它在 S 执行后、T 执行前成立。下面是Seq 的一个应用示例:


$ frac(upright(mono(A S S i G N)), upright(mono( ( a = 2 ) mono(b : m a ( b = 2 ) )))) frac(upright(mono(A S S i G N)), upright(mono( ( b = 2 ) mono(c : m b ( c = 2 ) )))) upright(mono(A S S i G N)) overbrace ( upright(mono( ( a = 2 ) mono(b : m a ";" c : m b ( c = 2 ) ))) ) ^ ( upright(mono(A S S i G N)) ) upright(mono( ( c = 2 ) mono( ( b = 2 ) mono( ( b = 2 ) )))) upright(mono( ( b = 2 ) mono( ( b = 2 ) ))) $


While 规则是最复杂的。条件 P 被称为#[#strong[不变式]]。它既是循环本身的前置和后置条件，也是其循环体的前置和后置条件。由于在执行循环体之前 B 必须为真，循环体的前置条件得以增强。类似地，由于在循环退出时 B 必须为假，循环的后置条件也得以增强。

考虑一个执行了 n 次#[#strong[迭代]]的循环。假设初始状态为 $S _ ( b u l l e t )$ ，且在循环的第 i 次迭代之后的状态为 $s _ ( i ^ ( circle.tiny ) )$ 那么以下条件将会成立:


$ ( ( sans(P s) ) _ ( circle.tiny ) ) & ( ( ) ) & ( ( sans(P s) ) _ ( circle.tiny ) and ( sans(B s) ) _ ( circle.tiny ) ) & ( ( ) ) & ( dots.c ) & ( ( ) ) & ( ( sans(P s) ) _ ( sans(n - 1) ) and ( sans(B s) ) _ ( sans(n - 1) ) ) & ( ( ) ) & ( ( sans(P s) ) _ ( sans(n) ) and not ( sans(B s) ) _ ( sans(n) ) ) $


如果 $n = 0$ ，我们立即可得 $sans(P) sans(s) _ ( circle.tiny ) and not sans(B) sans(s) _ ( circle.tiny )$ ，并且不会进入循环。Premise

Conseq 是唯一一个在其#[#strong[前提]]中包含逻辑公式（而非霍尔三元组）的规则。这些Discharge条件必须被#[#strong[解除]]，无论是使用纸笔还是使用证明助手。Conseq 可以用于增强前置条件（即使其限制更严格）、削弱后置条件（即使其限制更宽松），或者两者兼有。以下是一个推导示例:


$ frac(mono(x > 8 -> x > 4), ( mono(x > 8) ) mono(y := x ( y > 6) ) ) frac(mono(A S S I G M), mono(y > 4 -> y > 6)) mono(C o n s E Q) $


从上到下阅读该树，我们把三元组的前置条件从 $sans(X) >= 4$ 增强为 $sans(X) >= 8$ ，并将后置条件从 $y > 4$ 削弱为 $y > 0 。$ 我们也可以从下往上阅读该树:要证明三元组 $\{ x > 8 \}$ $y := x \{ y > 0 \}$ ，只需证明 $\{ x > 4 \} y := x \{ y > 4 \}$ 即可，其中前置条件被削弱，而后置条件被增强。

除了 Conseq 之外，其他规则都是#[#strong[语法驱动]]的:我们只需检查当前的语句，就能知道每种情况下该应用哪个规则。对于赋值语句，我们应用 Assign；对于 #[#strong[while]] 循环，我们应用 While；以此类推。

Seq、If 和 Conseq 规则是#[#strong[双向]]的:它们的结论形式均为 $\{ p \} dots.h \{ q \}$ ，其中 P 和Q 是不同的数学变量。这使得它们在应用时非常方便。通过将其他规则与 Conseq 结合，我们可以推导出双向的变体:


$ ( ) & ( ( ) frac(sans(P) -> sans(Q), ( sans(P) ) m a t h b i n ( sans(sans(s k i p)) ) ( sans(Q) ) ) sans(S K I P) ^ ( ' ) ) ( underline(( quad sans(P) -> sans(Q) [ sans(a) / sans(x) ] quad )) ) ( underline(( quad sans(sans(sans(sans(sans(sans(sans(( t e x ))))))))))) $


作为练习，您可以尝试使用 Skip、Assign 或 While 结合 Conseq 推导出这些规则。

= 10.3 霍尔逻辑的语义方法 <section>

在 Lean 中编码霍尔逻辑的一种自然方式是沿用我们在大步和小步语义中的做法:定义霍尔三元组的句法概念以及一个归纳谓词，为每条核心霍尔规则提供一个引入规则；为了表示前置条件和后置条件，我们在状态上使用谓词 $mono(( S t a t e -> P r o p ))$ 。随后，我们可以在大步语义上证明 soundness，其含义如下:只要 #[#strong[{P} S {Q}]] 可导出，且若 $sans(P s)$ 与 $( sans(S) , sans(s) ) ==> sans(t)$ 成立，则 #[#strong[Q t]] 成立。这仅是对霍尔三元组直观含义的逻辑呈现:

如果前置条件 P 在 S 执行前为真（即 $upright(~ P ~) s$ ），且执行正常终止（即#[#strong[\(S, s\)]] $==> frak( t )$ ，则后置条件 Q 在终止时为真（即 #[#strong[Q t]]）。

我们不采用这种方法，而是建议直接在 Lean 中以语义方式定义霍尔三元组，基于大步语义，使其#[#strong[按定义正确]]。随后我们将把霍尔规则作为定理推导，而不是把它们写成引入规则。结合使用谓词来表示公式，这种方法彻底采用语义化。

霍尔三元组（部分正确版）的定义如下:


$ ( ~ d e f ~ P a r t i a l H o a r e ~ ( P ~ : ~ S t a t e ~ -> ~ P r o p ) ~ ( S ~ : ~ S t m t ) ) $


= 10.3. 霍尔逻辑的语义方法 <1>

```txt
  (Q : State → Prop) : Prop :=
∀s t, P s → (S, s) ⟹ t → Q t
```

我们引入了一些#[#strong[语法糖]]，以 #[#strong[{\* P \*} S {\* Q \*}]] 代替 #[#strong[PartialHoare P S Q]]，从而更接近非形式语法 #[#strong[{P} S {Q}]]。

核心霍尔规则如下所示:

```verilog
theorem skip_intro {P} :
    {* P *} Stmt.skip {* P *}

theorem assign_intro (P) {x a} :
    {* fun s ↦ P s[x ↦ a s] *} Stmt.assign x a {* P *}

theorem seq_intro {P Q R S T} (hS : {* P *} S {* Q *})
      (hT : {* Q *} T {* R *}) :
    {* P *} S; T {* R *}

theorem if_intro {B P Q S T}
      (hS : {* fun s ↦ P s ∧ B s *} S {* Q *})
      (hT : {* fun s ↦ P s ∧ ¬ B s *} T {* Q *}) :
    {* P *} Stmt.ifThenElse B S T {* Q *}

theorem while_intro (P) {B S}
      (h : {* fun s ↦ P s ∧ B s *} S {* P *}) :
    {* P *} Stmt.whileDo B S {* fun s ↦ P s ∧ ¬ B s *}

theorem consequence {P P' Q Q' S}
      (h : {* P *} S {* Q *}) (hp : ∀s, P' s → P s)
      (hq : ∀s, Q s → Q' s) :
    {* P' *} S {* Q' *}
```

以上所有定理都有基于大步语义的证明。有些三元组需要引用状态，例如 #[#strong[assign\_intro]]中的前置条件。于是我们使用匿名函数来访问它。回想一下，P 与 #[#strong[fun s ↦ P s]] 是相等的（通过 η-转换）。此外，对于非形式写作 #[#strong[P → Q]] 的前提，在 Lean 中我们必须写作 #[#strong[∀s, P s → Q s]]。如第 9 章所述，赋值规则中的语法 #[#strong[s\[x ↦ n\]]] 表示与 s 相同的状态，只是它将 x 映射到 n。

可以从核心规则导出以下便利的规则:

```txt
theorem consequence_left (P') {P Q S}
      (h : {* P *} S {* Q *}) (hp : ∀s, P' s → P s) :
    {* P' *} S {* Q *}
```

```verilog
 theorem consequence_right (Q) {Q' P S}
       (h : {* P *} S {* Q *}) (hq : ∀s, Q s → Q' s) :
     {* P *} S {* Q' *}
 theorem skip_intro' {P Q} (h : ∀s, P s → Q s) :
     {* P *} Stmt.skip {* Q *}
 theorem assign_intro' {P Q x a}
       (h : ∀s, P s → Q s[x ↦ a s]):
     {* P *} Stmt.assign x a {* Q *}
 theorem seq_intro' {P Q R S T} (hT : {* Q *} T {* R *})
       (hS : {* P *} S {* Q *}) :
     {* P *} S; T {* R *}
 theorem while_intro' {B P Q S} (I)
       (hS : {* fun s ↦ I s ∧ B s *} S {* I *})
       (hP : ∀s, P s → I s)
       (hQ : ∀s, ¬ B s → I s → Q s) :
     {* P *} Stmt.whileDo B S {* Q *}
使用双向的 assign_intro'，我们可以导出赋值规则的正向版本：
 theorem assign_intro_forward (P) {x a} :
     {* P *}
     (Stmt.assign x a)
     {* fun s ↦ ∃n₀, P s[x ↦ n₀] ∧ s x = a s[x ↦ n₀] *}
     :=
  by
     apply assign_intro'
     intro s hP
     apply Exists.intro (s x)
     simp [*]
```

变量 $sans(n) _ ( circle.tiny )$ 代表赋值之前 x 的值。因此，在后置条件中， $s [ x |-> n _ ( circle.tiny ) ]$ 表示赋值之前的状态。由于 P 是前置条件，我们有 $sans(P) ( sans(s) [ sans(x) |-> sans(n) _ ( circle.tiny ) ] ) _ ( circle.tiny )$ 。此外，由 #[#strong[s x]] 给出的 x 的新值，必须等于表达式 a 在旧状态 $s [ x |-> n _ ( circle.tiny ) ]$ 中求值所得的值。

正向规则不如逆向规则方便，因为后置条件包含一个存在量词。也可以用类似风格陈述逆向规则，从而揭示一个隐藏的对称性:

```python
theorem assign_intro_backward (Q) {x a} :
    {* fun s ↦ ∃n', Q s[x ↦ n'] ∧ n' = a s *}
```

```txt
(Stmt.assign x a)
{* Q *}
```

注意，这个存在量词可以用单点规则消去（第 4.3 节）。于是我们得到熟悉的逆向规则 #[#strong[assign\_intro]]，其前置条件为 #[#strong[fun s ↦ P \(s\[x ↦ a s\]\)]]。

= 10.4 第一个程序:交换两个变量 <section>

让我们运用霍尔逻辑来验证第一个程序:一个三行程序，它交换变量 a 和b 的值，并使用 t 作为临时存储。该程序定义如下:

```txt
def SWAP : Stmt :=
  Stmt.assign "t" (fun s ↦ s "a");
  Stmt.assign "a" (fun s ↦ s "b");
  Stmt.assign "b" (fun s ↦ s "t")
```

正确性陈述如下:

```txt
theorem SWAP_correct (a₀ b₀ : ℕ) :
    {* fun s ↦ s "a" = a₀ ∧ s "b" = b₀ *}
    (SWAP)
    {* fun s ↦ s "a" = b₀ ∧ s "b" = a₀ *}
```

逻辑变量 #[#strong[a₀]] 和 #[#strong[b₀]]「冻结」了程序变量 a 和 b 的初始值，使我们可以在后置条件中引用它们。毕竟，使用 #[#strong[fun s ↦ s "a" = s "b" ∧ s "b" = s "a"]] 作为后置条件是没有意义的。

正确性证明如下:

```txt
by
  apply PartialHoare.seq_intro
  apply PartialHoare.seq_intro
  apply PartialHoare.assign_intro
  apply PartialHoare.assign_intro
  apply PartialHoare.assign_intro
  aesop
```

顺序组合规则和赋值规则的应用由程序的语法引导。程序中有两个顺序组合和三个赋值，因此对应规则也会被调用这么多次。最后我们得到一个非常不美观的子目标:

```txt
⊢ ∀s : State,
    s "a" = a₀ ∧ s "b" = b₀ →
    s["t" ↦ s "a"]["a" ↦ s["t" ↦ s "a"] "b"]
      ["b" ↦ s["t" ↦ s "a"]["a" ↦ s["t" ↦ s "a"] "b"] "t"] "a" = b₀ ∧
    s["t" ↦ s "a"]["a" ↦ s["t" ↦ s "a"] "b"]
     ["b" ↦ s["t" ↦ s "a"]["a" ↦ s["t" ↦ s "a"] "b"] "t"] "b" = a₀
```

幸运的是，#[#strong[simp \[\*\] at \*]] 可以大幅化简该子目标，而 #[#strong[aesop]] 甚至能完全自动地证明它。

= 10.5 第二个程序:两个数相加 <section>

我们的第二个例子计算 #[#strong[m + n]]，并将结果留在 m 中，只使用以下原始操作:#[#strong[k + 1]]、#[#strong[k - 1]] 和 #[#strong[k ≠ 0]]（对于任意 k ）:

```ocaml
def ADD : Stmt :=
  Stmt.whileDo (fun s ↦ s "n" ≠ 0)
    (Stmt.assign "n" (fun s ↦ s "n" - 1);
     Stmt.assign "m" (fun s ↦ s "m" + 1))
```

由于存在 #[#strong[while]] 循环，证明会更复杂:

```txt
theorem ADD_correct (n₀ m₀ : ℕ) :
    {* fun s ↦ s "n" = n₀ ∧ s "m" = m₀ *}
    (ADD)
    {* fun s ↦ s "n" = 0 ∧ s "m" = n₀ + m₀ *} :=
  PartialHoare.while_intro' (fun s ↦ s "n" + s "m" = n₀
    + m₀)
    (by
       apply PartialHoare.seq_intro'
        apply PartialHoare.assign_intro
        apply PartialHoare.assign_intro
         aesop)
    (by aesop)
    (by aesop)
```

第一步是应用带循环不变式的派生 #[#strong[while]] 规则。我们的不变式是，程序变量 n和 m 的和必须等于所需的数学结果 $n _ ( e ) + m _ ( e )$ , 其中 #[#strong[n₀]] 和 #[#strong[m₀]] 分别对应 n 和 m 的初始值，正如前置条件所要求的那样。

我们是怎样想出这个不变式的？即使对于简单循环，寻找合适的不变式也可能很有挑战。困难在于，不变式必须:

= 10.6. 验证条件生成器 <section>

+ 在进入循环时为真；
+ 如果在迭代之前为真，则在循环的每次迭代之后仍然为真；
+ 足够强，能够蕴含所需的循环后置条件。

像 #[#strong[True]] 这样的不变式满足要求 1 和 2，但通常不满足要求 $3 _ ( circle.tiny )$ 类似地，#[#strong[False]]满足要求 2 和 3，但不满足要求 1。在实践中，不变式往往具有如下形式:

= $"已完成工作" + "剩余工作" = "期望结果"$ <section>

其中 + 表示某个合适的运算符（不一定是加法）。当我们进入循环时，#[#strong[已完成工]]作通常会是 0（或其他合适的「零」值），而不变式变为

= 剩余工作 = 期望结果 <section>

这个等式必须能在循环开始处被证明:要么由前一条语句的后置条件推出，要么在没有前一条语句时，由整个程序所需的前置条件推出。当我们退出循环时，剩#[#strong[余工作]]应该是 0（或它的某种变体），而不变式变为

= 已完成工作 = 期望结果 <section>

#[#strong[已完成工作]]通常采取某个变量的形式，我们在其中累积结果；而#[#strong[剩余工作]]则类似于#[#strong[期望结果]]，但依赖于在循环内改变值的程序变量，并且会计入#[#strong[已完成工作]]。

对于 ADD 程序的循环，已完成工作是 m，剩余工作是 n，期望结果是 $n _ ( 0 ) + m _ ( 0 )$进入循环时，不变式 $m + n = n _ ( 0 ) + m _ ( 0 )$ 成立，因为此时 $sans(m) = sans(m_0)$ 且 $n = n _ ( 0 0 )$ 。（这个例子有些不同寻常，#[#strong[已完成工作]]不是 0，因为作为一种优化，我们复用了输入 m 作为累加器。）退出循环时，我们有 $n = 0$ ，因此不变式变为 $m = n _ ( 0 ) + m _ ( 0 )$ 。我们可以从 m 中取回结果。

#[#strong[while\_intro']] 定理被直接用作证明项。它产生三个子目标。不变式由所需的前置条件推出、以及它蕴含的所需后置条件这两个证明都是平凡的:它们只需要调用#[#strong[aesop]] 即可。唯一非平凡的子目标是执行循环体会保持不变式这一条件。

对于这个例子，霍尔逻辑确实很有帮助。直接对操作语义进行推理会很不方便，因为我们需要用归纳来推理 #[#strong[while]] 循环。借助霍尔逻辑，这个归纳已经在 #[#strong[while\_intro]]规则的证明中一劳永逸地完成了。

= 10.6 验证条件生成器 <1>

Verification Condition Generator

#[#strong[验证条件生成器]]（VCG）是应用霍尔逻辑规则的程序，它们产生必须手动证明Verification Condition的#[#strong[验证条件]]。我们可以把它们看作机械的公务员，负责处理霍尔逻辑中的繁文缛节。作为用户，我们必须在程序中以标注的形式提供足够强的循环不变式。数以百计的程序验证工具都基于这些原理。

Backward VCG 通常从后置条件逆向工作，使用#[#strong[逆向]]规则，即陈述以任意 Q 作为其后置条件的规则。这种做法的效果很好，因为霍尔逻辑的核心规则，也就是赋值规则，是逆向的。

我们可以使用 Lean 的元编程框架来定义一个简单的 $sans(V C G) _ ( circle.tiny )$ 首先，我们引入一个名为 #[#strong[Stmt.invWhileDo]] 的常量；除了循环条件 B 和循环体 S 之外，它还携带用户提供的不变式 I:

```txt
def Stmt.invWhileDo (I B : State → Prop) (S : Stmt) :
   Stmt :=
  Stmt.whileDo B S
```

我们为该构造提供两条霍尔规则:一条逆向规则和一条双向规则。二者都由双向的 #[#strong[while\_intro']] 规则来论证其正确性:

```txt
theorem invWhile_intro {B I Q S}
      (hS : {* fun s ↦ I s ∧ B s *} S {* I *})
      (hQ : ∀s, ¬ B s → I s → Q s) :
    {* I *} Stmt.invWhileDo I B S {* Q *} :=
  while_intro' I hS (by aesop) hQ
```

```c
theorem invWhile_intro' {B I P Q S}
      (hS : {* fun s ↦ I s ∧ B s *} S {* I *})
      (hP : ∀s, P s → I s) (hQ : ∀s, ¬ B s → I s → Q s
   ) :
    {* P *} Stmt.invWhileDo I B S {* Q *} :=
  while_intro' I hS hP hQ
```

上述规则只是把不变式标注用作它们的不变式。使用这个框架时，我们必须小心地为所有 #[#strong[while]] 循环标注合适的不变式。如果指定了错误的不变式，我们会遇到不可证明的子目标，这表明必须修正该不变式。

VCG 的代码相当简洁:

```txt
def matchPartialHoare : Expr → Option (Expr × Expr ×
   Expr)
  | (Expr.app (Expr.app (Expr.app
       (Expr.const ' ' PartialHoare _) P) S) Q) =>
    Option.some (P, S, Q)
  | _ =>
    Option.none

partial def vcg : TacticM Unit :=
```

```txt
do
  let goals ← getUnsolvedGoals
  if goals.length != 0 then
    let target ← getMainTarget
    match matchPartialHoare target with
    | Option.none           => return
    | Option.some (P, S, Q) =>
      if Expr.isAppOfArity S ' ' Stmt.skip 0 then
        if Expr.isMVar P then
          applyConstant ' ' PartialHoare.skip_intro
        else
          applyConstant ' ' PartialHoare.skip_intro
      else if Expr.isAppOfArity S ' ' Stmt.assign 2 then
        if Expr.isMVar P then
          applyConstant ' ' PartialHoare.assign_intro
        else
          applyConstant ' ' PartialHoare.assign_intro'
      else if Expr.isAppOfArity S ' ' Stmt.seq 2 then
        andThenOnSubgoals
          (applyConstant ' ' PartialHoare.seq_intro')
 vcg
      else if Expr.isAppOfArity S ' ' Stmt.ifThenElse 3
 then
        andThenOnSubgoals
          (applyConstant ' ' PartialHoare.if_intro) vcg
      else if Expr.isAppOfArity S ' ' Stmt.invWhileDo 3
 then
        if Expr.isMVar P then
          andThenOnSubgoals
            (applyConstant ' '
 PartialHoare.invWhile_intro) vcg
        else
          andThenOnSubgoals
            (applyConstant
 PartialHoare.invWhile_intro')
            vcg
      else
```

```txt
          failure

elab "vcg" : tactic =>
  vcg
```

VCG 提取第一个目标的目的并检查它。如果它是一个霍尔三元组，VCG 就检查其前置条件 P 和语句 S。如果前置条件是一个元变量（例如#[#strong[?P]]），只要存在逆向规则，VCG就会应用它（通过我们在第 8.7 节定义的 #[#strong[applyConstant]] 函数），因为这会实例化该元变量。否则，会使用一条双向规则，以任意变量作为其前置条件；这个前置条件可以与目标的前置条件匹配。对于#[#strong[while]] 循环，我们只考虑使用 #[#strong[Stmt.invWhileDo]]的程序，因为一般而言，我们无法以编程方式猜出不变式。

对于复合语句新产生的所有子目标，VCG 会递归调用自身（通过我们在第 8.7 节定义的 #[#strong[andThenOnSubgoals]] 函数）。

= 10.7 重新审视第二个程序:两个数相加 <section>

使用验证条件生成器，我们可以重新审视上文给出的 #[#strong[ADD]] 程序的正确性证明:

```txt
theorem ADD_correct_vcg (n₀ m₀ : ℕ) :
    {* fun s ↦ s "n" = n₀ ∧ s "m" = m₀ *}
    (ADD)
    {* fun s ↦ s "n" = 0 ∧ s "m" = n₀ + m₀ *} :=
  show {* fun s ↦ s "n" = n₀ ∧ s "m" = m₀ *}
     (Stmt.invWhileDo (fun s ↦ s "n" + s "m" = n₀ + m₀)
        (fun s ↦ s "n" ≠ 0)
        (Stmt.assign "n" (fun s ↦ s "n" - 1);
        Stmt.assign "m" (fun s ↦ s "m" + 1)))
     {* fun s ↦ s "n" = 0 ∧ s "m" = n₀ + m₀ *} from
  by
    vcg <;>
      aesop
```

首先，我们使用 #[#strong[show]] 为 #[#strong[while]] 循环标注不变式。回忆一下，#[#strong[show]] 命令会以计算等价的方式重述目标。这里，我们利用这个机制，将 #[#strong[Stmt.whileDo]] 替换为#[#strong[Stmt.invWhileDo]]，后者按定义等于 #[#strong[Stmt.whileDo]]。除此之外，该程序及其前置条件和后置条件都与定理陈述中的相同。

我们调用 #[#strong[vcg]] 作为第一个证明步骤。这会应用所有必要的霍尔规则，并留下一些子目标；这些子目标对 #[#strong[aesop]] 来说不在话下。

= 10.8 完全正确性的霍尔三元组 <section>

到目前为止，本章一直关注部分正确性。当我们陈述霍尔三元组 #[#strong[{P} S {Q}]]时，我们声称:如果程序 S 终止，那么最终状态会满足 Q；但当 S 不终止时，我们什么也不说。特别地，对于发散程序 #[#strong[while True do skip]]，我们可以证明任意后置条件。诚然，这太宽松了:如果考试要求你编写一个排序算法，你当然不应该交出 #[#strong[while True do skip]] 作为答案。

#[#strong[完全正确性]]是一个更强的概念；它除了部分正确性之外，还断言程序会正常终止。我们先关注部分正确性，是因为它更简单，而且无论如何它都是完全正确性的必要组成部分。

完全正确性的霍尔三元组具有 #[#strong[\[P\] S \[Q\]]], 的形式，其预期含义如下:

如果在执行 S 之前前置条件 P 成立，则执行会正常终止，并且后置条件

Q 在最终状态中成立。

对于确定性程序，这可以等价地表述如下:

如果在执行 S 之前前置条件 P 成立，则存在一个状态，使得执行在其中正常终止，并且后置条件 Q 在该状态中成立。

下面是一个有效的霍尔三元组示例:


$ [ mono(i) mono(1 0) ] mono(w h i l e i) < mono(1 0 d o i) : = mono(i) + mono(1) [ mono(i) = mono(1 0) ] $


对于 WHILE 语言，部分正确性与完全正确性的区别只涉及 #[#strong[while]] 循环（以及Variant包含它们的程序）。现在，#[#strong[while]] 的霍尔规则必须用一个#[#strong[变元 v]] 来标注；它是一个自然数，每次迭代都会减少一或更多:


$ frac(sans([ P and B and v = v _ ( circle.tiny ) ] S) sans([ P and v < v _ ( circle.tiny ) ]), sans([ P ] w h i l e B d o S) sans([ P and not B ])) sans(W H I L E not V A R) $


这里， $nabla _ ( b u l l e t )$ 是一个逻辑变量，它「冻结」v 的初始值，并且其作用域是整个前提；而 v 是一个数学变量（就像 P、B 和 S）。对于上面的例子，我们可以取 #[#strong[10 - i]] 作为变元（也可以取 #[#strong[50 - i]] 或 $1 9 2 4 - upright(i) s t a r upright(i)$

考虑一次执行 $s _ ( circle.tiny ) , s _ ( 1 ) , dots.h , s _ ( n - 1 ) , s _ ( n ) .$ ，它对应于 n 次循环迭代，如第 10.2 节所述。以下条件将会成立:


$ ( ) & ( ( ) sans(P s) _ ( circle.tiny ) quad sans(P s) _ ( i m a t h ) and sans(B s) _ ( i m a t h ) quad dots.c quad sans(P s) _ ( n - 1 ) and sans(B s) _ ( n - 1 ) quad sans(P s) _ ( n ) and not sans(B s) _ ( n ) ) ( ) & ( ( ) sans(v s) _ ( circle.tiny ) > quad sans(v s) _ ( i m a t h ) > dots.c > quad sans(v s) _ ( n - 1 ) > quad sans(v s) _ ( n ) ) $


Hoare Triple完全正确性的#[#strong[霍尔三元组]]理论将在本章的习题中展开。
