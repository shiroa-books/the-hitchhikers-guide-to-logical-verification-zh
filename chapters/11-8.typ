#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "8. 元编程", is-chapter: true)

和大多数证明助手一样，Lean 可以通过自定义策略和其他功能进行扩展。对Metaprogramming Lean 自身进行编程，而不仅仅是使用它，被称为#[#strong[元编程]]。Lean 的元编程框架大多使用与 Lean 输入语言相同的概念和语法，因此我们不需要学习不同的语言来对 Lean进行编程。单子被用来访问 Lean 的状态。

以归纳类型呈现的#[#strong[抽象语法树]]反映了内部数据结构。证明助手的内部结构通过Lean 函数公开，我们可以使用这些函数来访问当前目标、统一项、查询和修改全局语境，以及设置属性（例如 #[#strong[\@\[simp\]]]）。

下面是元编程的一些示例应用:

Negation Normal Form

目标转换（例如:应用安全的引入规则，将目标置于#[#strong[否定范式]]）；

Backtracking

启发式证明搜索（例如:结合#[#strong[回溯]]应用非安全的引入规则）；Decision Procedure

#[#strong[判定过程]]（例如:针对线性算术、命题逻辑）；

定义生成器（例如:归纳类型的 Haskell 风格的 #[#strong[deriving]]）；

建议工具（例如:定理查找器、反例生成器）；

导出器（例如:文档生成器）；

ad-hoc Boilerplate

#[#strong[特设]]证明自动化（为了避免#[#strong[样板代码]]或重复）。

正如数学家及 Lean 用户 Kevin Buzzard 所写的:1

如果你发现自己正在「#[#strong[刷怪]]」（借用电脑游戏的用语），一遍又一遍地做着同样的事情，因为你需要这样做才能取得进展，那么你可以试着说服一位计算机科学家为你编写一个策略（或者如果你足够勇敢，可以编写#[#strong[meta]]元 Lean 代码，甚至可以自己编写策略）。

1#link("https://xenaproject.wordpress.com/2020/02/09/lean-is-better-for-proper-maths-than-all-the-other-theorem-provers/")[https:\/\/xenaproject.wordpress.com\/2020\/02\/09\/lean-is-better-for-proper-maths-than-all-the-other-theorem-provers\/]

= 8.1 策略组合子 <section>

首先，有一些术语:如果应用一个策略产生了错误，则该策略#[#strong[失败]]；否则，它Succeed#[#strong[成功]]。策略成功的一种方式是完全证明目标。另一种方式是产生替换当前目标的新子目标。有些策略通过什么都不做来取得成功。

在编写我们自己的策略时，我们经常需要在多个目标上重复某些操作，或者在Tactic Combinator策略失败时进行恢复。在这种情况下，#[#strong[策略组合子]]会很有帮助。

最实用的策略组合子之一是 #[#strong[repeat' tactic]]。它在所有目标上重复调用#[#strong[tactic]]，然后在产生的子目标上调用，再在产生的子子目标上调用，依此类推，直到 #[#strong[tactic]]在所有可用目标上都失败为止。下面是一个涉及第 6 章中介绍的 #[#strong[Even]] 谓词的 #[#strong[repeat']]示例:

```txt
theorem repeat'_example :
    Even 4 ∧ Even 7 ∧ Even 3 ∧ Even 0 :=
  by
    repeat' apply And.intro
    repeat' apply Even.add_two
```

在第一个 #[#strong[repeat']] 行之后，证明状态包含四个目标:

```txt
⊢ Even 4       ⊢ Even 7       ⊢ Even 3       ⊢ Even 0
```

请注意，所有的合取项都消失了。第二个 #[#strong[repeat']] 重复应用定理 #[#strong[Even.add\_two: ∀k, Even k → Even \(k + 2\)]]，留下了这些目标:

```txt
⊢ Even 0       ⊢ Even 1       ⊢ Even 1       ⊢ Even 0
```

第一个和最后一个目标很烦人，因为它们对应于定理 #[#strong[Even.zero]]。我们可以在应用 #[#strong[Even.add\_two]] 失败时尝试应用 #[#strong[Even.zero]] 来证明它们。这可以通过以下方式实现:

```ocaml
theorem repeat'_first_example :
    Even 4 ∧ Even 7 ∧ Even 3 ∧ Even 0 :=
  by
    repeat' apply And.intro
    repeat'
      first
      | apply Even.add_two
      | apply Even.zero
```

= 8.1. 策略组合子 <1>

策略组合子 #[#strong[first | tactic]]1 #[#strong[| ⋯ | tactic]]n 首先尝试执行其第一个参数#[#strong[tactic]]1。如果失败，则尝试 #[#strong[tactic]]2，依此类推。如果所有指定的策略都失败，则整个组合子也会失败。在上面的示例中，我们还剩两个无法证明的目标:

```txt
⊢ Even 1                 ⊢ Even 1
```

下一个组合子 #[#strong[all\_goals tactic]] 在每个目标上恰好调用一次策略。该组合子仅在 #[#strong[tactic]] 在「所有」目标上都成功时才成功。在下面的示例中它会失败，因为 #[#strong[Even.add\_two]] 无法应用于目标 #[#strong[⊢ Even 0]]:

```txt
theorem all_goals_example :
    Even 4 ∧ Even 7 ∧ Even 3 ∧ Even 0 :=
  by
    repeat' apply And.intro
    all_goals apply Even.add_two -- fails
```

为了忽略 #[#strong[tactic]] 的失败，我们可以将其包装在 #[#strong[try]] 组合子中:

```txt
theorem all_goals_try_example :
    Even 4 ∧ Even 7 ∧ Even 3 ∧ Even 0 :=
  by
    repeat' apply And.intro
    all_goals try apply Even.add_two
```

```txt
⊢ Even 2       ⊢ Even 5       ⊢ Even 1       ⊢ Even 0
```

结构 #[#strong[try tactic]] 等价于 #[#strong[first | tactic | skip]]，其中 #[#strong[skip]] 是一个不做任何事情就成功的策略。因此 #[#strong[try tactic]] 总是成功。一个相关的策略是 #[#strong[done]]:如果没有剩余目标则成功，否则失败。

另一个变体是 #[#strong[any\_goals tactic]] 组合子。它尝试在每个目标上调用一次#[#strong[tactic]]，但与 #[#strong[all\_goals]] 不同，只要 #[#strong[tactic]] 在#[#strong[任何]]目标上成功，它就会成功。示例

```txt
 theorem any_goals_example :
     Even 4 ∧ Even 7 ∧ Even 3 ∧ Even 0 :=
   by
     repeat' apply And.intro
     any_goals apply Even.add_two
结果状态为
```


$ sans(F E v e n) 7 quad sans(F E v e n) 3 $


```txt
⊢ Even 2       ⊢ Even 5       ⊢ Even 1        ⊢ Even 0
```

这与前一个示例中的状态相同。通常，区别在于 #[#strong[any\_goals tactic]] 可能会失败，而 #[#strong[all\_goals try tactic]] 总是成功。

有时我们希望除非能完全证明一个目标，否则不去管它。组合子 $sans(r o l v e) | sans(t a c t i c _ ( 1 ))$ $| dots | ( t a c t i c ) _ ( frak( n ) )$ 首先尝试执行其第一个参数 $mono(t a c t i c _ ( 1 ))$ 。如果这未能证明目标，则尝试 #[#strong[tactic]]2，依此类推。如果所有指定的策略都未能证明目标，则整个组合子失败。（将此行为与 $( f i r s t ) | ( t a c t i c _ ( 1 ) ) | dots.c | ( t a c t i c _ ( n ) )$ 的行为进行比较，后者只要求指定的策略之一成功，而不要求证明目标。）考虑这个示例:

```txt
theorem any_goals_solve_repeat_first_example :
    Even 4 ∧ Even 7 ∧ Even 3 ∧ Even 0 :=
  by
    repeat' apply And.intro
    any_goals
      solve
      | repeat'
          first
          | apply Even.add_two
          | apply Even.zero
```

第一个和第四个目标已被证明，剩下的两个无法证明的目标与定理陈述中的完全一致:

请注意，#[#strong[repeat']] 组合子可能会导致无限循环。考虑这个示例:

```txt
theorem repeat'_Not_example :
    ¬ Even 1 :=
  by repeat' apply Not.intro
```

#[#strong[Not.intro]] 规则是 $( ? sans(a) -> sans(F a l s e) ) -> not ? sans(a)$ ，因此它应用一次将目标转换为 ⊢ #[#strong[Even 1 → False]]。由于 #[#strong[¬ ?a]] 被定义为 #[#strong[?a → False]]，该规则再次应用，再次产生相同的目标。该策略会发生死循环。

最后，「#[#strong[继而]]」运算符 #[#strong[\<;\>]] 可用于连接两个策略。左侧在第一个目标上执行。右侧在产生的每个子目标上执行（但不在原始的第二个、第三个等目标上执行）。因此，我们可以这样写

```txt
by
  induction n <;>
    aesop
```

而非更冗长的版本

```txt
by
  induction n with
  | zero       => aesop
  | succ n' ih => aesop
```

= 8.2 宏 <section>

让我们通过将自定义策略编码为宏，来进行一些实际的元编程。该策略体现了我们在上面的 #[#strong[solve]] 示例中硬编码的行为:

```ocaml
macro "intro_and_even" : tactic =>
  ' (tactic|
      (repeat' apply And.intro
       any_goals
         solve
         | repeat'
             first
             | apply Even.add_two
             | apply Even.zero))
```

第一行将 #[#strong[intro\_and\_even]] 声明为属于 #[#strong[tactic语法范畴]]的宏。在其余行中，' #[#strong[\(tactic| tactic\)]] 结构将指定的策略 #[#strong[tactic]] 嵌入到宏中。策略本身是使用标准语法指定的。

一旦我们定义了自定义策略，就可以在证明中调用它:

```txt
theorem intro_and_even_example :
    Even 4 ∧ Even 7 ∧ Even 3 ∧ Even 0 :=
  by
    intro_and_even
```

这会产生子目标

#[#strong[⊢ Even 3]]

```txt
 def traceGoals : TacticM Unit :=
   do
     logInfo m!"Lean version {Lean.versionString}"
     logInfo "All goals:"
     let goals ← getUnsolvedGoals
     logInfo m!"{goals}"
     match goals with
     | []    => return
      _ :: _ =>
       logInfo "First goal's target:"
       let target ← getMainTarget
       logInfo m!"{target}"

 elab "trace_goals" : tactic =>
   traceGoals
这段代码有许多有趣的特性：
第一行声明了一个类型为 TacticM Unit 的函数 traceGoals ⸺ 这是返回
 Unit（一个基数为 1 的平凡类型）的策略类型。注意，元编程函数的定义使用
 了与任何 Lean 函数相同的语法。
```

= 8.3 元编程单子 <section>

宏是一种可用于编写简单证明自动化的机制。然而，对于大多数元编程任务，我们需要使用元编程单子:#[#strong[MetaM]] 和 #[#strong[TacticM]]。

#[#strong[MetaM]] 结合了几种单子的属性:

它是一个状态单子，提供对全局#[#strong[语境]]（包括所有定义和归纳类型）、记法和属性（例如 #[#strong[\@\[simp\]]] 定理列表）等的访问。

它的行为类似于选项单子。元程序 #[#strong[failure]] 表示策略已失败。

它支持#[#strong[追踪]]，因此我们可以使用程序 #[#strong[logInfo]] 来显示消息。

它支持指令式结构，例如 #[#strong[for]]–#[#strong[in]] 循环、#[#strong[continue]] 语句和#[#strong[return]] 语句。

#[#strong[TacticM]] 通过目标管理扩展了 #[#strong[MetaM]]:它提供对目标列表的访问。它还允许我们运行 Lean 来填充表达式中的隐式 #[#strong[{ }]] 和类型类 #[#strong[\[ \]]] 参数、展开宏等等。

在 Lean 内部，每个目标都表示为一个#[#strong[元变量 ?m]]，代表一个缺失的项（通常是一个证明项）。每个元变量都有一个类型（通常是一个命题）和一个局部语境，指定了可以用来证明与该元变量相关联的目标的变量和假设。

让我们通过定义一个利用 #[#strong[TacticM]] 追踪功能的策略，来实际使用一下 #[#strong[TacticM]]。Main Goal该策略将显示 Lean 版本号、目标列表以及第一个目标的目的（Lean 称之为#[#strong[主目标]]）:

= 8.3. 元编程单子 <1>

第二行进入了单子。其余行是访问 Lean 内部结构的带作用的操作。

#[#strong[m!"]]…" 语法指定了一个字符串，其中每个出现的 #[#strong[{term}]]（其中 #[#strong[term]] 是一个Lean 项）都会被求值并序列化为字符串。例如，如果 #[#strong[Lean.versionString]]是「v4.24.0」，那么 #[#strong[m!"Lean version {Lean.versionString}"]] 会求值为字符串「Lean version v4.24.0」。

最后两行使用 #[#strong[elab]] 命令，告诉 Lean 的解析器将字符串「trace\_goals」识别为一个策略。当 Lean 遇到这个策略时，它会运行 #[#strong[elab]] 命令主体中的元程序⸺在这里是 #[#strong[traceGoals]]。（当我们之前使用更高层级的 #[#strong[macro]] 命令时，#[#strong[elab]] 是在底层被调用的。）

下面是一个展示如何使用新策略的示例:

```txt
theorem Even_18_and_Even_20 (α : Type) (a : α) :
    Even 18 ∧ Even 20 :=
  by
    apply And.intro
    trace_goals
    intro_and_even
```

将鼠标悬停在 #[#strong[trace\_goals]] 上，可见输出如下:

```txt
Lean version v4.24.0
All goals:
[case left
α : Type
a : α
⊢ Even 18

 case right
α : Type
a : α
⊢ Even 20]
First goal's target:
Even 18
```

虽然 Lean 使用熟悉的 #[#strong[C ⊢ P]] 语法显示目标，但它们实际上是元变量。上述程序中使用的常量具有以下类型:

```txt
          logInfo : MessageData → TacticM Unit
getUnsolvedGoals : TacticM (List MVarId)
   getMainTarget : TacticM Expr
```

其中 #[#strong[MessageData]] 代表消息，#[#strong[MVarId]] 代表元变量标识符，而 #[#strong[Expr]] 代表项。

= 8.4 第一个示例:一个 Assumption 策略 <assumption>

我们的第一个较大的示例实现了一个 #[#strong[hypothesis]] 策略，它像预定义的 #[#strong[assumption]]策略一样，寻找正确类型（即正确的命题）的假设，并应用它来证明目标:

```txt
def hypothesis : TacticM Unit :=
  withMainContext
    (do
       let target ← getMainTarget
       let lctx ← getLCtx
       for ldecl in lctx do
         if ! LocalDecl.isImplementationDetail ldecl
   then
           let eq ← isDefEq (LocalDecl.type ldecl)
   target
           if eq then
             let goal ← getMainGoal
             MVarId.assign goal (LocalDecl.toExpr ldecl)
             return
       failure)

elab "hypothesis" : tactic =>
  hypothesis
```

在 #[#strong[hypothesis]] 函数中，我们首先提取第一个目标的目的和局部语境。为了确保 #[#strong[getLCtx]] 给出的是当前第一个目标的局部语境，我们将整个 #[#strong[do]] 块传递给 #[#strong[withMainContext]]函数。通常，任何 #[#strong[TacticM]] 计算都是在环境局部语境中执行的，该语境为表达式中出现的自由变量赋予了意义。#[#strong[withMainContext]] 函数将此局部语境设置为当前第一个目标的局部语境。

在 #[#strong[do]] 块内部，我们使用方便的单子结构 #[#strong[for]]–#[#strong[in]] 遍历局部语境中的所有声明。对于每个不是所谓「实现细节」（即 Lean 插入的对用户不可见的假设）的局部变量或假设 h，我们检查其类型（通常是其命题）在计算和元变量实例化后是否等于目标。如果是，我们获取与第一个目标关联的元变量，并将 h 分配给它，从而证明该目标。最后，我们 #[#strong[return]]。

由于目标由元变量表示，将一个项分配给元变量 #[#strong[?m]] 是 Lean 证明目标的底层方式。该项中出现的新元变量对应于必须证明的新子目标。

下面是 #[#strong[hypothesis]] 的一个简单调用:

= 8.5. 表达式 <section>

```txt
theorem hypothesis_example {α : Type} {p : α → Prop} {a
    : α}
      (hpa : p a) :
    p a :=
  by hypothesis
```

如果我们添加追踪，那么可以看到在找到匹配的假设 #[#strong[hpa]] 并成功应用之前，会依次尝试 α、p 和 a。

该示例使用了以下新常量:

```txt
                          getLCtx : TacticM LocalContext
LocalDecl.isImplementationDetail : LocalDecl → Bool
                          isDefEq : Expr → Expr → TacticM Bool
                   LocalDecl.type : LocalDecl → Expr
                      getMainGoal : TacticM MVarId
                    MVarId.assign : MVarId → Expr → TacticM Unit
                 LocalDecl.toExpr : LocalDecl → Expr
                failure {α : Type} : TacticM α
```

= 8.5 表达式 <1>

Expression Term元编程框架围绕着#[#strong[表达式]]（或项）的类型 #[#strong[Expr]] 展开。表达式的一个重要组成部Name分是类型为 #[#strong[Name]] 的#[#strong[名称]]。我们从它们开始。

名称可以使用单反引号指定。例如， 'x 代表名称 x，它可以赋予变量或常量。在引用常量时，我们必须指定包括命名空间在内的完整名称；因此，要引用第 6 章中的 #[#strong[Even]] 谓词，我们必须编写 ' #[#strong[LoVe.Even]] 而非 ' #[#strong[Even]]。

如果我们想引用一个现有的常量，Lean 提供了双反引号语法，它使用 Lean 通常Elaboration的名称#[#strong[详译]]规则查找名称，并将其扩展为完整名称。因此， ' #[#strong[Even]] ' 和 ' '#[#strong[LoVe.Even]]都指向名称 #[#strong[LoVe.Even]]，而如果我们编写一些未声明的名称（如 ' ' #[#strong[EvenIf]]），Lean会报错。

类型 #[#strong[Expr]] 的定义如下:

```txt
inductive Expr : Type where
  | const : Name → List Level → Expr
  | sort   : Level → Expr
  | fvar   : FVarId → Expr
  | mvar   : MVarId → Expr
  | app    : Expr → Expr → Expr
  | lam    : Name → Expr → Expr → BinderInfo → Expr
```

```txt
| bvar : Nat → Expr
| forallE : Name → Expr → Expr → BinderInfo → Expr
| letE : Name → Expr → Expr → Expr → Bool →
 Expr
| lit    : Literal → Expr
| mdata : MData → Expr → Expr
| proj   : Name → Nat → Expr → Expr
```

让我们来看看主要的构造子:

#[#strong[Expr.const name levels]] 代表名为 #[#strong[name]] 的常量，例如 #[#strong[Nat.add]] 或Universe Levels ℕ。#[#strong[levels]] 参数代表#[#strong[宇宙层级]]，这一概念将在第 12 章中进行解释。例如，#[#strong[Expr.const]] ' ' #[#strong[Nat.add \[\]]] 代表 #[#strong[Nat.add]]，而 #[#strong[Expr.const]] ' ' #[#strong[Nat \[\]]] 代表 #[#strong[Nat]]（即 ℕ）。

#[#strong[Expr.sort level]] 用于表示类型的类型。例如，#[#strong[Expr.sort Level.zero]]代表 #[#strong[Prop]]，而#[#strong[Expr.sort \(Level.succ Level.zero\)]] 代表 #[#strong[Type]]。

#[#strong[Expr.fvar id]] 代表局部语境中的自由变量（例如 a、h）。#[#strong[id]] 参数是该变量的唯一标识符。

#[#strong[Expr.mvar id]] 代表元变量，即带问号的变量 #[#strong[?m]]。#[#strong[id]] 参数是该元变量的唯一标识符。

```txt
Expr.app t u 代表函数 t 应用于参数 u。例如，
 Expr.app (Expr.const ' Nat.succ ' [] (Expr.const ' ' Nat.zero
  []) 代表 Nat.succ Nat.zero。
```

#[#strong[Expr.lam name σ t bi]] 代表匿名函数（或 λ-表达式）。#[#strong[name]] 参数是绑定变量的名称，σ 参数是绑定变量的类型，t 参数是函数体，而 #[#strong[bi]] 参数存储该变量是显式 #[#strong[\( \)]]、隐式 #[#strong[{ }]] 还是类型类 #[#strong[\[ \]]] 参数。

#[#strong[Expr.bvar i]] 代表绑定变量，使用的是一种被称为#[#strong[De Bruijn 索引]]的记法。Binder #[#strong[Expr.var 0]] 指代由最近的#[#strong[绑定子]]绑定的变量，#[#strong[Expr.var 1]] 指代由第二近的绑定子绑定的变量，依此类推。

因此，

```txt
Expr.lam ' x (Expr.const ' ' Nat []) (Expr.bvar 0)
  BinderInfo.default
```

代表 #[#strong[fun x : ℕ ↦ x]]，而

```txt
Expr.lam ' x (Expr.const ' Nat []) '
  (Expr.lam ' y (Expr.const ' Nat []) (Expr.bvar 1) '
     BinderInfo.default)
  BinderInfo.default
```

```verilog
theorem abc_a (a b c : Prop) (h : a ∧ b ∧ c) :
    a :=
  And.left h

theorem abc_b (a b c : Prop) (h : a ∧ b ∧ c) :
    b :=
  And.left (And.right h)

theorem abc_bc (a b c : Prop) (h : a ∧ b ∧ c) :
    b ∧ c :=
  And.right h

theorem abc_c (a b c : Prop) (h : a ∧ b ∧ c) :
    c :=
  And.right (And.right h)
```

```txt
         Expr.forallE dummy (Expr.const ' ' Nat [])
           (Expr.const ' Bool []) BinderInfo.default
代表 ℕ → Bool。
```

= 8.6. 第二个示例: 一个合取式分解策略 <section>

```txt
代表 fun x y : ℕ ↦ x。
```

ep n en #[#strong[Expr.forallE name σ τ bi]] 代表可能#[#strong[依值]]的函数类型。#[#strong[name]] 参数是绑定变量的名称，σ 参数是定义域类型，τ 参数是结果类型，而 #[#strong[bi]] 与上述 #[#strong[Expr.lam]]相同。例如，

```txt
Expr.forallE ' n (Expr.const ' ' Nat [])
  (Expr.app (Expr.const ' ' Even []) (Expr.bvar 0))
  BinderInfo.default
```

代表 #[#strong[\(n : ℕ\) → Even n]]（也写成 #[#strong[∀n : ℕ, Even n]]），而

= 8.6 第二个示例:一个合取式分解策略 <section>

在本节和下一节中，我们定义了另外两个完成明确任务的策略。这两个策略中的第一个被称为 #[#strong[destruct\_and]]，它自动消除前提中的合取式。我们的目标是使如下证明自动化:

在每种情况下，我们都希望只需编写 #[#strong[by destruct\_and h]] 作为证明。

我们的策略依赖于一个辅助函数，该函数以证明项 #[#strong[hP]]（最初是假设 h）作为参Conjunct数，我们从中提取#[#strong[合取项]]:

```txt
partial def destructAndExpr (hP : Expr) : TacticM Bool
   :=
  withMainContext
    (do
       let target ← getMainTarget
       let P ← inferType hP
       let eq ← isDefEq P target
       if eq then
         let goal ← getMainGoal
         MVarId.assign goal hP
         return true
       else
         match Expr.and? P with
         | Option.none        => return false
         | Option.some (Q, R) =>
           let hQ ← mkAppM ' ' And.left #[hP]
           let success ← destructAndExpr hQ
           if success then
             return true
           else
             let hR ← mkAppM ' ' And.right #[hP]
             destructAndExpr hR)
```

与 #[#strong[hypothesis]] 一样，我们将整个 #[#strong[do]] 块传递给 #[#strong[withMainContext]] 函数。这确保了 #[#strong[inferType]] 和 #[#strong[isDefEq]] 在正确的局部语境中运行。

在 #[#strong[do]] 块内部，我们首先提取第一个目标的目的和 #[#strong[hP]] 的类型（通常是其命题）P。如果它们在计算和元变量实例化后相等，我们就通过分配其元变量来关闭目标，就像我们在 #[#strong[hypothesis]] 示例中所做的那样，并返回 #[#strong[true]] 表示成功。否则，我们检查 #[#strong[hP]] 的命题是否具有 #[#strong[Q ∧ R]] 的形式。如果是，我们使用证明项 #[#strong[hQ := And.left hP]]（它是 Q 的证明）递归调用辅助函数。如果成功，则完成；否则，我们尝试证明项 #[#strong[hR := And.right hP]]（它是 R 的证明）。

注意函数定义开始处的关键字 #[#strong[partial]]。这里需要它是因为 Lean 无法证明该函数总是终止。由于该函数仅用作元程序，而不是在命题内部，因此终止是可选的，我们可以通过指定 #[#strong[partial]] 来禁用终止检查。

同样值得注意的是 #[#strong[mkAppM]] 函数，它用于构造常量对参数数组的#[#strong[柯里化]]应用。数组类似于列表，但书写时带有前缀符号 \#（例如 #[#strong[\#\[1, 2, 3\]]]）。使用 #[#strong[mkAppM]] 比多次应用 #[#strong[Expr.app]] 构造子更方便。此外，#[#strong[mkAppM]] 允许我们省略隐式参数（例如命题 Q 和 R），否则我们必须将它们作为参数提供给 #[#strong[And.left]] 和 #[#strong[And.right]]。

= 8.6. 第二个示例: 一个合取式分解策略 <1>

主函数剩下的工作很少了:

```txt
def destructAnd (name : Name) : TacticM Unit :=
  withMainContext
    (do
       let h ← getFVarFromUserName name
       let success ← destructAndExpr h
       if ! success then
         failure)
```

```txt
elab "destruct_and" h:ident : tactic =>
  destructAnd (getId h)
```

该函数使用 #[#strong[getFVarFromUserName]] 获取假设 h，并调用辅助函数。如果辅助函数返回 #[#strong[false]]，则策略失败。

我们现在可以在这些动机性示例中使用我们的新工具了:

```txt
theorem abc_a_again (a b c : Prop) (h : a ∧ b ∧ c) :
    a :=
  by destruct_and h
```

```txt
theorem abc_b_again (a b c : Prop) (h : a ∧ b ∧ c) :
    b :=
  by destruct_and h
```

```txt
theorem abc_bc_again (a b c : Prop) (h : a ∧ b ∧ c) :
    b ∧ c :=
  by destruct_and h
```

```txt
theorem abc_c_again (a b c : Prop) (h : a ∧ b ∧ c) :
    c :=
  by destruct_and h
```

上述元程序中使用了以下新常量:

```txt
           inferType : Expr → TacticM Expr
           Expr.and? : Expr → Option (Expr × Expr)
              mkAppM : Name → Array Expr → TacticM Expr
getFVarFromUserName : Name → TacticM Expr
```

= 8.7 第三个示例:一个直接证明查找器 <section>

有时我们陈述了一个定理，证明了它，后来才意识到该定理已经存在。这可以通过使用 #[#strong[prove\_direct]] 来防止，该策略会遍历所有可用的定理，并检查其中是否有一个可以证明当前目标。我们将分步审阅其代码。

第一步是一个函数 #[#strong[isTheorem]]，如果声明是公理或定理，它返回 #[#strong[true]]，否则返回 #[#strong[false]]:

```txt
def isTheorem : ConstantInfo → Bool
  | ConstantInfo.axiomInfo _ => true
  | ConstantInfo.thmInfo _ => true
  | _                       => false
```

我们将使用此函数来过滤掉我们不感兴趣的声明。

下一个函数将名为 #[#strong[name]] 的定理应用于当前目标:

```txt
def applyConstant (name : Name) : TacticM Unit :=
  do
    let cst ← mkConstWithFreshMVarLevels name
    liftMetaTactic (fun goal ↦ MVarId.apply goal cst)
```

给定一个名称，#[#strong[mkConstWithFreshMVarLevels]] 函数创建一个代表该常量的表达式 #[#strong[cst]]。函数名称中提到的「全新元变量层级」将在第 12 章中变得更加清晰。#[#strong[MVarId.apply]]（不要与 #[#strong[MVarId.assign]] 混淆）然后将该常量应用于当前目标，设置 #[#strong[?m]] := #[#strong[cst ?m1]] … #[#strong[?m]]n，并返回代表 #[#strong[cst]] 前提的全新元变量 #[#strong[?m]]j。

#[#strong[liftMetaTactic]] 函数检索第一个目标的标识符，在底层 #[#strong[MetaM]] 单子中对该目标运行给定的函数，并将该目标替换为函数返回的子目标。

下一个函数实现了一个其行为类似于 #[#strong[\<;\>]] 但可以从元程序中使用的组合子:

```ocaml
def andThenOnSubgoals (tac₁ tac₂ : TacticM Unit) :
    TacticM Unit :=
  do
    let origGoals ← getGoals
    let mainGoal ← getMainGoal
    setGoals [mainGoal]
    tac₁
    let subgoals₁ ← getUnsolvedGoals
    let mut newGoals := []
    for subgoal in subgoals₁ do
      let assigned ← MVarId.isAssigned subgoal
      if ! assigned then
```

```txt
    setGoals [subgoal]
    tac₂
    let subgoals₂ ← getUnsolvedGoals
    newGoals := newGoals ++ subgoals₂
setGoals (newGoals ++ List.tail origGoals)
```

#[#strong[TacticM]] 单子跟踪当前要证明的目标。我们可以使用 #[#strong[getGoals]] 获取列表，并使用 #[#strong[setGoals]] 设置列表。如果我们希望策略暂时专注于特定的子目标，设置子目标列表是非常有用的。

在这里，我们首先专注于第一个目标（#[#strong[setGoals \[mainGoal\]]]）并调用第一个策略。对于产生的每个子目标，我们专注于它（#[#strong[setGoals \[subgoal\]]]）并调用第二subsubgoals个策略。从第二个策略产生的所有未解决的子子目标都收集在可变变量 #[#strong[newGoals]]中。由于证明一个目标有时会实例化另一个元变量，我们在每次迭代中检查当前子目标的元变量是否已被分配，如果是，则跳过该子目标。最后，我们更新目标以包含所有待处理的目标:#[#strong[newGoals]] 中的目标，以及 #[#strong[origGoals]] 中除第一个目标外所有我们尚未考虑的目标。

通常，在策略结束时，我们应该确保目标列表由所有待证明的目标组成。否则，我们可能会遇到一些令人费解的错误，例如:

```txt
declaration has metavariables
```

我们还需要一个策略，它尝试使用由其名称指定的定理来证明目标，并调用#[#strong[hypothesis]] 来证明任何产生的子目标:

```txt
def proveUsingTheorem (name : Name) : TacticM Unit :=
  andThenOnSubgoals (applyConstant name) hypothesis
```

最后，我们准备好审阅主函数了:

```txt
def proveDirect : TacticM Unit :=
  do
    let origGoals ← getUnsolvedGoals
    let goal ← getMainGoal
    setGoals [goal]
    let env ← getEnv
    for (name, info)
        in SMap.toList (Environment.constants env) do
      if isTheorem info && ! ConstantInfo.isUnsafe info
   then
        try
```

```txt
      proveUsingTheorem name
      logInfo m!"Proved directly by {name}"
      setGoals (List.tail origGoals)
      return
    catch _ =>
      continue
failure
```

```txt
elab "prove_direct" : tactic =>
  proveDirect
```

我们专注于第一个目标，然后遍历环境中声明的所有常量。如果该常量是一个定理，并且不是「unsafe」（一个与我们的不安全规则和策略概念无关的 Lean 概念），我们尝试使用我们的辅助函数 #[#strong[proveUsingTheorem]] 来应用它。如果成功，就打印「Proved directly by #[#strong[name]]」，其中 #[#strong[name]] 是该定理的名称，然后返回。如果失败，就继续遍历。如果整个遍历都结束了，就报告失败。

下面是该策略的实际应用:

```txt
theorem Nat.symm (x y : ℕ) (h : x = y) :
    y = x :=
  by prove_direct
```

这将打印「Proved directly by symm」。

该消息很有帮助，因为我们可以直接应用指定的定理，而无需依赖相对较慢的#[#strong[prove\_direct]] 策略。具体来说，我们可以结合#[#strong[hypothesis]] 来应用定理 #[#strong[symm]]，如下所示:

```txt
theorem Nat.symm_manual (x y : ℕ) (h : x = y) :
    y = x :=
  by
    apply symm
    hypothesis
```

以下是本示例中出现的新常量列表:

= 8.8. 杂项策略 <section>

```scala
mkConstWithFreshMVarLevels : Name → TacticM Expr
             liftMetaTactic : (MVarId → MetaM (List MVarId)) →
                             TacticM Unit
               MVarId.apply : MVarId → Expr → MetaM (List MVarId)
                   getGoals : TacticM (List MVarId)
                   setGoals : List MVarId → TacticM Unit
          MVarId.isAssigned : MVarId → TacticM Bool
                     getEnv : TacticM Environment
                SMap.toList : ConstMap → List (Name × ConstantInfo)
     Environment.constants : Environment → ConstMap
     ConstantInfo.isUnsafe : ConstantInfo → Bool
```

至此，我们对 #[#strong[prove\_direct]] 的审阅就结束了。在 #[#strong[mathlib]] 中也有一个类似的策略，名为 #[#strong[apply?]]。

= 8.8 杂项策略 <1>

虽然本章的重点是开发新策略，但我们也遇到了三个预定义的策略。

= skip <skip>

#[#strong[skip]] 策略在不执行任何操作的情况下成功。在我们开发自定义策略时，它有时可用作构建基块。

= done <done>

如果还有一些剩余目标，#[#strong[done]] 策略会产生失败；否则，它在不执行任何操作的情况下成功。与 #[#strong[skip]] 一样，它可以用作构建基块。

= apply? <apply>

#[#strong[apply?]] 策略在加载的库中搜索能够精确证明目标的定理。成功时，它会建议Formalization一种形式为 #[#strong[exact]] …的策略调用，该调用可以插入到#[#strong[形式化]]中。

= 8.9 新引入的 Lean 结构总结 <lean>

#[#strong[声明]]

#[#strong[partial]] 作为可能不终止的元程序声明的前缀

#[#strong[引号]]

' n 引用一个字面名称' ' n 引用一个经过详译和检查的字面名称

#[#strong[策略]]

#[#strong[apply?]] 搜索能够证明当前目标的定理#[#strong[done]] 如果还有目标剩余，则失败#[#strong[skip]] 不执行任何操作

= 策略组合子 <2>

#[#strong[\<;\>]] 在第一策略产生的所有子目标上调用第二策略

#[#strong[all\_goals]] 在每个目标上调用一次策略，并期望全部成功

#[#strong[any\_goals]] 在每个目标上调用一次策略，并期望至少一个成功

#[#strong[first | ⋯ | ⋯]] 依次尝试这些策略，直到其中一个成功为止

#[#strong[repeat']] 在所有目标和子目标上重复调用策略，直到失败为止

#[#strong[solve | ⋯ | ⋯]] 尝试通过依次尝试这些策略来完全证明当前目标

#[#strong[try]] 尝试调用一个策略；如果失败，则不执行任何操作

#[#strong[第三部分]]

= 程序语义 <section>
