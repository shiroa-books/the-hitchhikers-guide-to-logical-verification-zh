#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "12. 数学的逻辑基础", is-chapter: true)

Logical Foundation

在本章中，我们将更深入地探讨 Lean 的#[#strong[逻辑基础]]。这里描述的大多数特性都特别适合用于定义数学对象，并证明关于它们的定理。更多细节可参考 Carneiro 的硕士论文 \[6\]。

= 12.1 宇宙 <section>

Dependent Type Theory Term

在#[#strong[依值类型论]]中，不仅所有项都有类型，所有类型也都有类型。我们已经多次见到这种情况。PAT 原理告诉我们把证明看作项，把命题看作类型。例如，定理


$ ( o A n d . i n t r o : forall a b , a -> b -> a and b ) $


实际上是一个类型为 #[#strong[∀a b, a → b → a ∧ b]] 的项 #[#strong[]]，而这个类型本身又有一个类型:


$ mono(forall a b "," a -> b -> a and b : P r o p) $


那么 #[#strong[Prop]] 的类型是什么？#[#strong[Prop]] 与我们目前构造出的几乎所有类型都拥有相同的类型:


$ ( P r o p ) : ( T y p e ) $


#[#strong[Type]] 的类型又是什么？最简单的方案是令 #[#strong[Type : Type]]，但这一选择会导致 Girard悖论，即类型论中对应于 Russell 悖论的东西。为了避免不一致性，我们需要一个新的、更大的类型来容纳 #[#strong[Type]], 并称之为 #[#strong[Type 1]]。#[#strong[Type 1]] 本身的类型是 #[#strong[Type 2]]，依此类推:


$ & sans(T y p e) quad : sans(T y p e) mono(1) & sans(T y p e) mono(1) : sans(T y p e) mono(2) & sans(T y p e) mono(2) : sans(T y p e) mono(3) $


事实上，不带参数的 #[#strong[Type]] 是 #[#strong[Type 0]] 的缩写。如果我们想把 #[#strong[Prop]] 纳入这个层级，可以使用语法 #[#strong[Sort u]]，其中 #[#strong[Sort 0]] 是 #[#strong[Prop]] 的别名，而 $upright(( S o r t )) ( u + 1 )$ 是#[#strong[Type u]] 的别名。这个层级由下面的类型判断刻画:


$ overline(sans(C) tack.r sans(S o r t) sans(u) : sans(S o r t) (sans(u) + 1)) sans(S o l a r) $


Universe

Universe Level

所有这些包含其他类型的类型称为#[#strong[宇宙]]，表达式 #[#strong[Sort u]] 中的 u 称为#[#strong[宇宙层级]]。尽管宇宙层级看起来像是类型 ℕ 的项，但实际上它们甚至不是项。

除了到处写 #[#strong[Type]] 外，你也可以写 #[#strong[Type \_]]，让定理稍微更一般一些，而不必考虑宇宙层级。Lean 随后会创建一个新的宇宙变量。这有助于维持一种错觉:我们仿佛工作在一个方便的逻辑中，其中 $( sans(T y p e) ) : ( sans(T y p e) )$ 成立，但又不会引入任何悖论。实践中，对大多数计算机科学和数学而言，#[#strong[Type 0]] 已经足够大。

= 12.2 Prop 的特殊性 <prop>

虽然 #[#strong[Prop]] 看似很好地嵌入了宇宙层级，但它在若干方面不同于其他宇宙。

= 12.2.1 非直谓性 <section>

从其他类型构造新类型时（例如从 #[#strong[α : Type u]] 和 #[#strong[β : Type v]] 构造 $alpha -> beta$ ），新构造的类型比它的每个组成部分都更复杂，因此自然应将它放入所涉及的最大宇宙中（例如 $frak( a ) -> frak( ( beta ) ) : sans(T y p e) ( sans(m a x) sans(u) sans(v) )$ ）。Lean 正是这样做的。下面的类型规则一般性地表达了依值类型中的这一思想:


$ frac(sans(C) tack.r sans(o) : sans(T y p e) sans(u) quad sans(C) "," sans(x) : sans(o) tack.r sans(tau) [ sans(x) ] : sans(T y p e) sans(v), sans(C) tack.r ( sans(x) : sans(o) ) -> sans(tau) [ sans(x) ] : sans(T y p e) sans(( m a x u v ))) sans(A R R O W) sans(- T y P E) $


Predicativity

#[#strong[Type]] 宇宙的这种行为称为#[#strong[直谓性]]。一般来说，直谓性意味着对象#[#strong[不可以]]通过一个范围涵盖该对象自身的量词来定义。

然而，让 #[#strong[Prop]] 表现得不同会很方便。我们希望表达式 $forall sans(n):sans(N),sans(n)=sans(n)$ 具有类型 $sans(P r o p)$ ，毕竟它是一个命题。展开 ∀ 的语法糖后，这个表达式与 $( sans(n) : sans(N) ) -> sans(n) = sans(n)$相同。如果这里是 Type 而不是 #[#strong[Prop]]，上面的类型规则会给出


$ ( sans(n) : sans(N) ) -> sans(n) = sans(n) : sans(T y p e) $


为了仍然强制 $forall sans(n):sans(N),sans(n)=sans(n)$ 这样的表达式具有类型 #[#strong[Prop]]，我们需要一条特殊的类型规则，处理主体为 #[#strong[Prop]] 的 ∀ 表达式:


$ frac(sans(C) tack.r sans(o) : sans(S o r t u) wide sans(C) "," sans(x) : sans(o) tack.r sans(tau) [ sans(x) ] : sans(P r o p), sans(C) tack.r ( sans(Y x) : sans(o) , sans(tau) [ sans(x) ] ) : sans(P r o p)) sans(A R R O W - P R O P) $


该规则给出


$ forall sans(n) : sans(N) , sans(n) = sans(n) : sans(P r o p) $


正如我们所希望的那样。上面的两条类型规则可以概括为单条规则


$ frac(sans(C r o : S o r t u) quad sans(C "," x : o r t [ x ] : S o r t v), sans(C r) ( sans(x : o) ) -> tau [ sans(x) ] : sans(S o r t) ( sans(i m a x) sans(u v) )) mono(A R R O W) $


其中 $sans(i m a x) u p l u s theta = theta$ ，并且 $upright(i m a x) union (v+1) = upright(max) union (v+1).$ 。这种行为称为 #[#strong[Prop]] 的Impredicativity#[#strong[非直谓性]]。一般来说，非直谓性意味着对象#[#strong[可以]]通过一个范围涵盖它自身的量词来定义。

= 12.2.2 证明无关性 <section>

Proof Irrelevance

#[#strong[Prop]] 和 #[#strong[Type]] 的第二个区别是#[#strong[证明无关性]]。它意味着同一命题 a 的任意两个证明都是相等的:

$& ( mono(t h e o r e m ~ p r o o f "_" i r r e l ~ ( a : P r o p ) ~ ( h "_" ~ h "_" ~ : ~ a ) ~ :) ) & ( wide mono(h "_" = h "_" : :) ) & ( wide mono(b y ~ "_" r f l) )$

在 Lean 中，这一等式是在计算意义下的#[#strong[语法等价]]，因此允许我们使用 #[#strong[rfl]] 策略。将命题看作类型、将证明看作该类型的元素时，证明无关性意味着一个命题要Inhabitant么是空类型，要么恰好有一个#[#strong[居留元]]。如果命题是空类型，它就是假的；如果命题恰好有一个居留元，它就是真的。如本章稍后将看到的，证明无关性在对依值类型进行推理时非常有用。

在第 6.3 节中，我们看到过一幅并排描绘 #[#strong[Bool]] 和#[#strong[Prop]] 解释的图。那幅图没有考虑证明无关性，并为同一个命题显示了多个证明。现在我们知道这并不准确。下面是修订后的图:


$ s c r i p t s t y l e ( B o o l ) : quad b o x e d ( quad b o x e d ( quad ) quad ) quad upright(P r o p) : quad b o x e d ( quad b o x e d ( quad ) quad b o x e d ( quad ) quad ) $


如果我们在脑中把 #[#strong[Bool]] 的两个元素（#[#strong[false]] 和 #[#strong[true]]）与 #[#strong[Prop]] 的两个类型（#[#strong[False]] 和 #[#strong[True]]）对应起来，就会看到 #[#strong[Prop]] 几乎与 #[#strong[Bool]] 相同，只是类型为 #[#strong[Prop]]的命题可以按照 PAT 原理存储证明。下表总结了这种情况:


$ ( mono(f r u e . i n t r o : T r u e : P r o p) ) ( mono(f r a l s e) ) ( mono(f r u e) ) ( mono(t r u e) ) ( mono(F a l s e : P r o p) ) ( mono(: T r u e) ) ( mono(: T r u e) ) ( mono(: B o o l) ) ( mono(: T y p e) ) ( mono(: B o o l) ) ( mono(: T y p e) ) $


为了让证明无关性成立，Lean 必须放弃归纳谓词的「无混淆」性质。事实上，Inductive Predicate同一命题的各种证明当然应当被「混淆」。这只涉及#[#strong[归纳谓词]]（例如 #[#strong[Even]]），而不涉Inductive Type及一般的#[#strong[归纳类型]]（例如 #[#strong[List α]]）。

其他系统和逻辑做出了不同选择。例如，Rocq 默认是证明相关的，但兼容证明无关性。同伦类型论以及其他构造性或直觉主义类型论建立在等式证明中的数据之上，因此与证明无关性不兼容。

= 12.2.3 没有大消去 <section>

#[#strong[Prop]] 和 #[#strong[Type]] 的另一个区别是，#[#strong[Prop]] 不允许#[#strong[大消去]]:通常不可能从命题的证明中提取信息并在程序中使用（也就是在一个属于 #[#strong[Type]] 的类型的值中使用）。毕竟，由于证明无关性，给定命题的所有证明都相等，因此它们不能携带能将彼此区分开的特定信息。

假设我们能够在程序内部从证明中提取信息。例如，我们可以在如下函数定义中使用 #[#strong[match]] 构造:

```txt
-- fails
def unsquare (i : ℤ) (hsq : ∃j, i = j * j) : ℤ :=
  match hsq with
  | Exists.intro j _ => j
```

#[#strong[unsquare]] 函数接受一个平方数 i，以及一个证明 i 确实是平方数的证明 #[#strong[hsq]]，并返回从该证明中提取出的、平方前的数 j。Lean 报告错误

```txt
tactic 'induction' failed, recursor 'Exists.casesOn'
can only eliminate into Prop
```

如果它接受了这个定义，我们就可以如下推出 #[#strong[False]]。令

```txt
hsq₁ := Exists.intro 3 (by linarith)
hsq₂ := Exists.intro (-3) (by linarith)
```

为 #[#strong[∃j, \(9 : ℤ\) = j \* j]] 的两个证明。注意，它们为 j 使用了不同的#[#strong[见证]]（3 对#[#strong[-3]]）。于是我们有 #[#strong[unsquare 9 hsq₁ = 3]] 以及 #[#strong[unsquare 9 hsq₂ = -3]]。然而，由证明无关性可知 #[#strong[hsq₁ = hsq₂]]。因此，#[#strong[unsquare 9 hsq₂]] 等于 3。但我们已经确定它等于 #[#strong[-3]]。这意味着 #[#strong[3 = -3]]，矛盾。

缺少大消去的一个不幸后果是，我们不能通过模式匹配和递归来执行#[#strong[规则归纳]]（第 4.8 Measure节）。这种归纳依赖于一个「#[#strong[度量]]」⸺一个到 ℕ 的函数，用来给参数赋予大小。没有大消去，就无法有意义地定义该度量。这解释了为什么我们总是使用 #[#strong[induction]]策略进行规则归纳。

作为折中，Lean 允许#[#strong[小消去]]，它只消去到 #[#strong[Prop]] 中；而大消去可以消去到任意大的宇宙 #[#strong[Type u]] 中。这意味着，只要 #[#strong[match]] 表达式本身位于证明中，我们就可以使用 #[#strong[match]] 分析证明的结构、提取存在见证等等。

Syntactic Subsingleton

作为进一步的折中，Lean 允许对#[#strong[语法子单例]]进行大消去:这指 #[#strong[Prop]] 中至多只能以一种方式证明的类型。例如，#[#strong[False]] 没有证明，而 #[#strong[a ∧ b]] 的所有证明都形如#[#strong[And.intro \_ \_]]。（递归地说，a 和 b 可能有多种证明方式。）更精确地说，语法子单例是一个归纳定义，它至多有一个构造子，并且其参数要么是 #[#strong[Prop]]，要么作为结果类型的直接参数出现。当我们把 #[#strong[h : a ∧ b]] 与 #[#strong[And.intro ha hb]] 匹配时，没有关于 h 的信息会泄漏出来。

= 12.3 选择公理 <section>

Axiom of Choice

Lean 的逻辑包含#[#strong[选择公理]]，它使得我们能够获得任意非空类型的某个任意元素。考虑下面这个预定义谓词:

```txt
inductive Nonempty (α : Sort u) : Prop
  | intro (val : α) : Nonempty α
```

该谓词表示 α 至少有一个元素。为了证明 #[#strong[Nonempty α]]，我们必须向 #[#strong[Nonempty.intro]]提供一个 α 值:

```txt
theorem Nat.Nonempty :
    Nonempty ℕ :=
  Nonempty.intro 0
```

由于 #[#strong[Nonempty]] 居于 #[#strong[Prop]]，大消去不可用，因此我们不能提取在 #[#strong[Nonempty α]]的证明中使用的那个元素。

在 Lean 中，选择公理采取函数的形式:给定 #[#strong[Nonempty α]] 的证明，它返回一个任意的 α 值:

$( C l a s s i c a l "_" c h o i c e ) \{ ( a : S o r t u ) \} : ( N o n e m p t y a -> a )$

我们无法知道返回的元素是否与用于证明 #[#strong[Nonempty α]] 的元素相同。它只是 α的一个任意元素。

常量 #[#strong[Classical.choice]] 是#[#strong[不可计算]]的。如果我们用 #[#strong[\#reduce]] 或 #[#strong[\#eval]] 询问 Lean 它的值，Lean 会拒绝计算它。换言之，证明可以是项，但它们不一定是程序。这也是一些逻辑学家偏好在没有选择公理的情况下工作的原因之一。相比之下，绝大多数数学家并不反对该公理。

与证明无关性以及大、小消去不同，选择公理并未内建于 Lean 内核，它只是核心库中的一个公理，我们可以自由选择不使用它。如果定义使用 #[#strong[Classical.choice]]来定义 #[#strong[Type]] 中的常量，Lean 要求我们用 #[#strong[noncomputable]] 关键字标记这些定义。下列工具依赖于 #[#strong[Classical.choice]]:

函数 #[#strong[Classical.choose]] 称为#[#strong[希尔伯特选择算子]]。如果我们不关心具体是哪一个，它能帮助我们找到 #[#strong[∃a : α, p a]] 的一个见证。它的伴随定理 #[#strong[Classical.choose\_spec]]给出一个证明，说明该见证确实是一个见证。

$( & ( wide ( ( C l a s s i c a l "_" c h o o s e : ( exists a : a , p a ) -> a ) ) ) & ( ( ( C l a s s i c a l "_" c h o o s e "_" s p e c : forall h : ( exists a : a , p a ) , p ( C l a s s i c a l "_" c h o o s e h ) ) ) ) )$

直观上，选择算子告诉我们:「说服我存在一个满足 p 的元素，我就给你这样一个元素。」

我们也可以推导出传统形式的选择公理:

$& ( mono(C l a s s i c a l "_" a x i o m 0 f C h o i c e) ( mono(a p) : mono(T y p e) ) \{ mono(R) : mono(a) -> mono(sans(sans(sans(sans(sans(sans(sans(sans(sans(sans(sans(sans(sans(sans(sans(sans(sans(m a t)))))))))))))))))))$

从选择公理以及#[#strong[命题外延性]] 和 #[#strong[函数外延性]]（#[#strong[propext]]、#[#strong[funext]]）出发，我Law of Excluded Middle们可以推导出#[#strong[排中律]]:


$ ( C l a s s i c a l "_" e m : forall a : P r o p , a v "_" a ) $


有了排中律，每个命题都是#[#strong[可判定]]的。这意味着我们可以基于某个命题是否为真进行分类讨论，从而构造证明。

= 12.4 子类型 <section>

在适用时，归纳类型是一种非常方便的定义机制，但许多数学构造并不符合这SubtypeQuotient种模式。Lean 提供了两种替代方案来处理这些情况:#[#strong[子类型]]和商。

Subtyping

#[#strong[子类型化]]是一种从既有类型创建新类型的机制。给定一个关于#[#strong[基类型]]元素的谓词，子类型只包含基类型中满足该谓词的那些元素。更精确地说，子类型包含元素 –证明偶对，它们把基类型的一个元素与该谓词对此元素为真的证明组合起来。

下图描绘了一个由保留基类型五个元素中的两个而创建的子类型:

#image("/images/inline-006.jpg", alt: "")

基类型

#image("/images/inline-007.jpg", alt: "")

子类型

子类型化适用于那些无法定义为归纳类型的类型。例如，任何试图按如下思路Finite Set定义#[#strong[有限集]]类型的尝试

= 12.4. 子类型 <1>

```txt
inductive Finset (α : Type) : Type where
  | empty : Finset α
  | insert : α → Finset α → Finset α
```

都会失败，因为给定集合可能有多个表示。例如，#[#strong[{1, 2}]] 可以用以下任何一种方式表示，甚至还有更多方式:

```python
         Finset.insert 1 (Finset.insert 2 Finset.empty)
         Finset.insert 2 (Finset.insert 1 Finset.empty)
Finset.insert 1 (Finset.insert 1 (Finset.insert 2 Finset.empty))
```

作为替代，我们可以把有限集定义为那些有限的（可能无限的）集合的子类型。一般地，子类型具有如下语法

= {变量 : 基类型 \/\/ 变量的性质} <section>

我们在第 4.6 节见过一个例子，即 #[#strong[{i : ℕ \/\/ i ≤ n}]]，它由满足 #[#strong[i ≤ n]] 的自然数 i 组Context成，其中 n 固定在#[#strong[语境]]中。基类型是 ℕ，性质是 #[#strong[fun i ↦ i ≤ n]]。同一类型还有一种不那么形象但也许更不易混淆的语法:#[#strong[ ℕ \(fun i ↦ i ≤ n\)]]。我们的介绍性例子，即某个类型 α 上的有限集类型，被指定为 #[#strong[{A : Set α \/\/ Set.Finite A}]]，其中当且仅当参数有限时，#[#strong[Set.Finite]] 为 #[#strong[True]]。最后，注意 α 上的任何集合 A都可以转换为类型 #[#strong[{a : α \/\/ a ∈ A}]]。

= 12.4.1 第一个例子:满二叉树 <section>

为了说明子类型，我们将在第 5.8 节的 #[#strong[Tree]] 类型基础上，定义一种#[#strong[满二叉树]]类型。在第 6.6.3 节中，我们引入了谓词 #[#strong[IsFull]]:当一棵树的每个节点都有零个或两个子节点时，它为真。基于这个类型和这个谓词，我们可以如下构造一个只包含满二叉树的子类型 #[#strong[FullTree]]:

```txt
def FullTree (α : Type) : Type :=
  {t : Tree α // IsFull t}
```

这是以下定义的语法糖

```txt
def FullTree (α : Type) : Type :=
  @Subtype (Tree α) IsFull
```

其中 #[#strong[Subtype]] 定义如下:

```txt
inductive Subtype {α : Type} (p : α → Prop) : Type
  | mk : (x : α) → p x → Subtype p
```

#[#strong[FullTree]] 的元素本质上是依值类型化的偶对，其中第一个分量是一棵树 t，第二个分量是 t 为满的证明。例如，下面定义了一棵空的满二叉树，以及一棵由单个标记为 6 的内部节点组成的满二叉树:

```txt
def nilFullTree : FullTree ℕ :=
  Subtype.mk Tree.nil IsFull.nil

def fullTree6 : FullTree ℕ :=
  Subtype.mk (Tree.node 6 Tree.nil Tree.nil)
    (by
       apply IsFull.node
       apply IsFull.nil
       apply IsFull.nil
       rfl)
```

给定一个类型为 #[#strong[FullTree]] 的值，我们可以通过 #[#strong[Subtype.val]] 和 #[#strong[Subtype.property]]取回它的两个分量:

```txt
#reduce Subtype.val fullTree6
#check Subtype.property fullTree6
```

子类型最吸引人的方面是:只要操作保持子类型性质，我们就可以把基类型上的操作#[#strong[提升]]到子类型上，而不必从零开始构建一个库。我们只需要围绕基类型中的常量定义「包装器」。一般来说，围绕基类型上的操作 f 定义这样的包装器包含三个步骤:

+ 从包装器参数中提取基类型值；
+ 在这些基类型值上调用 f；
+ 使用 #[#strong[Subtype.mk]] 封装结果，同时给出一个证明，说明所得基类型值满足子类型性质。

利用这一过程，如果 #[#strong[Tree]] 函数保持性质 #[#strong[IsFull]]，我们就可以把它们提升为#[#strong[FullTree]] 函数。例如，若要把 #[#strong[mirror]] 操作从类型 #[#strong[Tree → Tree]] 提升到类型#[#strong[FullTree → FullTree]]，我们必须

+ 从包装器参数中提取 #[#strong[Tree]]；
+ 在该 #[#strong[Tree]] 上调用 #[#strong[mirror]]；
+ 使用 #[#strong[Subtype.mk]] 封装结果，同时给出一个证明，说明所得 #[#strong[Tree]] 满足 #[#strong[IsFull]]。对于步骤 3，我们必须从参数中提取 #[#strong[IsFull]] 的证明，并使用第 6.6.3 节中的定理#[#strong[IsFull\_mirror]]。把所有内容放在一起，我们就得到

```txt
def FullTree.mirror {α : Type} (t : FullTree α) :
    FullTree α :=
```

= 12.4. 子类型 <2>

```txt
Subtype.mk (LoVe.mirror (Subtype.val t))
  (by
     apply IsFull_mirror
     apply Subtype.property t)
```

输入是子类型 #[#strong[FullTree]] 的一个元素 t。我们把 t 分解为 #[#strong[Subtype.val t : Tree]] 和 #[#strong[Subtype.property t : IsFull t]]。我们使用前面的 #[#strong[mirror]] 函数反转t 的树分量，并使用定理 #[#strong[IsFull\_mirror]] 以及 t 的性质分量，来证明条件 #[#strong[IsFull \(mirror \(Subtype.val t\)\)]]。

最后，我们使用 #[#strong[Subtype.mk]] 构建一个偶对，其中包含所得树以及该树为满的证明。#[#strong[Subtype.mk]] 构造子既可以看作类似偶对的构造子，也可以看作从 #[#strong[Tree]] 到#[#strong[FullTree]] 的强制转换，其第二个参数保证该强制转换是安全的。

对于关于子类型的证明，下面的定理很有用:

```txt
Subtype.eq : Subtype.val ?a = Subtype.val ?b → ?a = ?b
```

该定理说明，如果两个子类型值的 #[#strong[Subtype.val]] 分量相等，那么这两个子类型值相等。Lean 中证明无关这一点至关重要，因为我们不希望子类型中出现仅证明不同的虚假重复值。下面展示如何使用 #[#strong[Subtype.eq]] 证明 #[#strong[FullTree]] 的镜像的镜像就是该 #[#strong[FullTree]] 本身:

```txt
theorem FullTree.mirror_mirror {α : Type}
      (t : FullTree α) :
    (FullTree.mirror (FullTree.mirror t)) = t :=
  by
    apply Subtype.eq
    simp [FullTree.mirror, LoVe.mirror_mirror]
```

应用定理 #[#strong[Subtype.eq]] 并展开 #[#strong[full\_Tree.mirror]] 的定义，会得到子目标

```ocaml
mirror (mirror (Subtype.val t)) = Subtype.val t
```

它与第 5.8 节中定理 #[#strong[mirror\_mirror]] 的陈述相匹配。

= 12.4.2 第二个例子:向量 <section>

作为第二个例子，考虑下面的#[#strong[向量]]定义:

```scala
def Vector (α : Type) (n : ℕ) : Type :=
  {xs : List α // List.length xs = n}
```

向量被定义为具有给定长度的列表。对于列表而言，所有长度的列表只有一个类型。对于向量而言，每个向量长度都有一个专门的类型。这一方案的优点是，向

Scalar Product量加法和#[#strong[标量积]]等操作要求所涉及的两个向量具有相同长度。我们在第 5.10 节见过一种不太实用的向量定义。

可以使用 #[#strong[Subtype.mk]] 从列表构建向量:

```txt
def vector123 : Vector ℤ 3 :=
  Subtype.mk [1, 2, 3] (by rfl)
```

向量上的基本操作可以通过以下方式定义:用 #[#strong[Subtype.val]] 和 #[#strong[Subtype.property]]分解向量，操作底层列表，然后用 #[#strong[Subtype.mk]] 重新组合。例如，我们可以如下定Componentwise Negation义整数向量的#[#strong[逐分量取负]]:

```ocaml
def Vector.neg {n : ℕ} (v : Vector ℤ n) : Vector ℤ n :=
  Subtype.mk (List.map Int.neg (Subtype.val v))
    (by
       rw [List.length_map]
       exact Subtype.property v)
```

我们使用函数 #[#strong[List.map]] 对底层列表的每个条目取负，并使用定理 #[#strong[List.length\_map]]说明这不会改变列表长度。

使用 #[#strong[Subtype.eq]]，我们可以证明下面关于 #[#strong[Vector.neg]] 的定理:

```txt
theorem Vector.neg_neg (n : ℕ) (v : Vector ℤ n) :
    Vector.neg (Vector.neg v) = v :=
  by
    apply Subtype.eq
    simp [Vector.neg]
```

应用 #[#strong[Subtype.eq]] 会把目标化归为证明底层列表上的相应性质。随后我们可以使用#[#strong[simp]] 完成证明。

= 12.5 商类型 <section>

商是数学中的一种强大构造，可用于定义 ℤ、ℝ 以及许多其他集合。Lean 支持Quotient Type#[#strong[商类型]]，也就是类型上的对应物。与子类型化一样，商化也从已有类型构造新类型。与子类型不同，商类型包含基类型的所有元素，只是基类型中某些不同的元素在商Partition类型中可能被视为相等。用数学术语说，商类型同构于基类型的一个#[#strong[划分]]。下图展示了一个由三路划分构建出的商类型:

#image("/images/inline-008.jpg", alt: "")

#image("/images/inline-009.jpg", alt: "")

基类型

#image("/images/inline-010.jpg", alt: "")

子类型

商类型

= 12.5. 商类型 <1>

图中的商类型只有三个元素，由灰色椭圆表示。这些元素中的每一个都对应于一个或多个基类型元素。

构造商类型的先决条件是一个基类型 τ，以及一个等价关系#[#strong[R : τ → τ → Prop]]，它指定基类型中的哪些元素将在商中被视为相等。为了构造商类型，我们首先需要Equivalence Relation Setoid证明 R 是 τ 上的#[#strong[等价关系]]。配备了等价关系的类型 τ 称为集族。在 Lean 中，Setoid Type Class是一个#[#strong[类型类]]。我们可以使用命令声明一个实例

```txt
instance τ.Setoid : Setoid τ :=
  { r    := R
   iseqv :=
     { refl := …
       symm :=
       trans := … } }
```

其中省略号代表相应性质缺失的证明。此外，这个实例声明为 #[#strong[R a b]] 引入了记法$a approx b _ ( 0 )$ 更重要的是，我们现在可以使用商类型 #[#strong[Quotient τ.Setoid]] 了。

每个元素 #[#strong[a : τ]] 都属于 #[#strong[Quotient τ.Setoid]] 中的某个元素，该元素由 #[#strong[Quotient.mk τ.Setoid a]] 给出，其中


$ mono(Q u o t i e n t "_" m k) \{ frak( a ) : mono(T y p e) \} -> ( frak( s ) : mono(S e t o i d) frak( a ) ) -> frak( a ) -> mono(Q u o t i e n t) frak( s ) $


表达式 #[#strong[Quotient.mk τ.Setoid a]] 颇为冗长。幸运的是，Lean 允许我们把它缩写为 #[#strong[⟦a⟧]]。

下面的公理保证，满足 R 的元素对在商类型中确实相等:

$( Q u o t i e n t "_" s o u n d \{ a b : tau \} : a s b -> [ a ] overline(Delta) [ b ] )$

一个陈述了其逆命题的定理:


$ ( Q u o t i e n t "_" e x a c t \{ a b : tau \} : [ a ] = [ b ] -> a approx b ) $


最后，我们可以使用 #[#strong[Quotient.lift]]，把类型为 #[#strong[τ → υ]] 的函数提升到 #[#strong[Quotient τ.Setoid → υ]]，其中 υ 是某个任意类型；它满足下面这个在计算意义下的语法等式。给定某个 #[#strong[f : τ → υ]]，以及 #[#strong[h : ∀a b, a ≈ b → f a = f b]]，我们有


$ mono(Q u o t i e n t "_" l i f t f h [ overline(a) ] = f a) $


对所有 #[#strong[a : τ]] 成立。参数 h 是 f 与 ≈ #[#strong[兼容]]的证明；换言之，它不会区分 ≈-等价的参数。

= 12.5.1 第一个例子:整数 <section>

作为商类型的第一个例子，我们将构造整数。一种方便的方法是在自然数偶对上构造商。其思想是，自然数偶对 $( p , n )$ 表示整数 $p - n _ ( 0 )$ 这样，我们可以用 $( p , theta )$表示所有非负整数 p，用 $( 0 , n )$ 表示所有负整数 $- sans(n) _ ( 0 )$ 我们还会得到同一整数的更多表示；例如，#[#strong[\(7, 0\)]]、#[#strong[\(8, 1\)]]、#[#strong[\(9, 2\)]] 和 #[#strong[\(10, 3\)]] 都表示整数 $7 _ ( circle.tiny )$

首先，我们需要注册想要使用的等价关系。当 $p _ ( 1 ) - n _ ( 1 )$ 与 $p _ ( z ) - n _ ( z )$ 给出同一个整数时，我们希望两个偶对 $( sans(p) _ ( 1 ) , sans(n) _ ( 1 ) )$ 和 $( p _ ( z ) , n _ ( z ) )$ 相等。然而，条件 $p_(1)-n_(1)=p_(2)-n_(2)$不可行，因为 ℕ 上的减法行为不佳（例如 $9 - 1 = 9$ ）。因此，我们改用依赖加法的条件 $p_(1) + n_(2) = p_(2) + n_(1)$ 。

Reflexivity Symmetry Transitivity我们给出等价关系的定义，随后证明它具有#[#strong[自反性]]、#[#strong[对称性]]和#[#strong[传递性]]:

```txt
    instance Int.Setoid : Setoid (ℕ × ℕ) :=
      { r :=
          fun (p₁, n₁) (p₂, n₂) ↦
           p₁ + n₂ = p₂ + n₁
        iseqv :=
          { refl :=
             by
               intro pn
               rfl
            symm :=
             by
                intro pn₁ pn₂ h
               simp [h]
            trans :=
             by
               intro pn₁ pn₂ pn₃ h₁₂ h₂₃
               linarith } }
现在我们可以用 ≈ 表示该等价关系：
    theorem Int.Setoid_Iff (p₁ n₁ p₂ n₂ : ℕ) :
        (p₁, n₁) ≈ (p₂, n₂) ↔ p₁ + n₂ = p₂ + n₁ :=
      by rfl
   随后我们可以把整数定义为
    def Int : Type :=
      Quotient Int.Setoid
   我们可以把整数零定义为
```

= 12.5. 商类型 <2>

```txt
def Int.zero : Int :=
  ⟦(0, 0)⟧
```

事实上，任何形如 #[#strong[⟦\(m, m\)⟧]] 的项都表示零:

```txt
theorem Int.zero_Eq (m : ℕ) :
    Int.zero = ⟦(m, m)⟧ :=
  by
    rw [Int.zero]
    apply Quotient.sound
    rw [Int.Setoid_Iff]
    simp
```

接下来，我们在新的整数上定义加法。要在商类型上定义函数，我们不能像归纳类型那样简单地通过模式匹配来定义它们。相反，我们先在基类型上定义函数，然后把该定义提升到商上。为此，我们必须证明函数 f 的定义不依赖于所选择的Equivalence Class#[#strong[等价类]]代表元（即 #[#strong[a ≈ b → f a = f b]]）。函数 #[#strong[Quotient.lift]]（用于一元函数）和#[#strong[Quotient.lift₂]]（用于二元函数）可用于以这种方式提升函数。

加法可以定义为对自然数偶对逐分量相加。随后我们需要证明它可以提升为商上的函数:只需说明 #[#strong[pn₁ ≈ pn₁']] 和 #[#strong[pn₂ ≈ pn₂']] 蕴含

```txt
   ⟦(prod.fst pn₁ + prod.fst pn₂ , prod.snd pn₁ + prod.snd pn₂ )⟧
= ⟦(prod.fst pn₁' + prod.fst pn₂', prod.snd pn₁' + prod.snd pn₂')⟧
形式化地：
```

```txt
def Int.add : Int → Int → Int :=
  Quotient.lift₂
    (fun (p₁, n₁) (p₂, n₂) ↦ ⟦(p₁ + p₂, n₁ + n₂)⟧)
    (by
       intro pn₁ pn₂ pn₁' pn₂' h₁ h₂
       apply Quotient.sound
       rw [Int.Setoid_Iff] at *
       linarith)
```

所得函数 #[#strong[Int.add]] 具有预期行为:

```verilog
theorem Int.add_Eq (p₁ n₁ p₂ n₂ : ℕ) :
    Int.add ⟦(p₁, n₁)⟧ ⟦(p₂, n₂)⟧ =
    ⟦(p₁ + p₂, n₁ + n₂)⟧ :=
  by rfl
```

如果 Lean 一开始就允许我们把这个定理输入为 #[#strong[Int.add]] 的定义，那会非常方便，大概使用如下语法:

这会是一种漂亮而直观的语法，但若没有定义与 ≈ 兼容的证明，我们就能定义荒谬的函数，并用它们推出 #[#strong[False]]。例如，我们可以定义

```txt
-- fails
def Int.fst : Int → ℕ
  | ⟦(p, n)⟧ => p
```

注意，#[#strong[Int.fst ⟦\(0, 0\)⟧ = 0]] 且 #[#strong[Int.fst ⟦\(1, 1\)⟧ = 1]]。然而，由于 #[#strong[⟦\(0, 0\)⟧ = ⟦\(1, 1\)⟧]]，我们得到 #[#strong[0 = 1]]，矛盾。

我们可以使用特征定理 #[#strong[Int.add\_Eq]] 证明关于 #[#strong[Int.add]] 的其他定理，例如

```txt
theorem Int.add_zero (i : Int) :
    Int.add Int.zero i = i :=
  by
    induction i using Quotient.inductionOn with
    | h pn =>
      cases pn with
      | mk p n => simp [Int.zero, Int.add]
```

我们调用 #[#strong[induction]] 策略，并以 #[#strong[Quotient.inductionOn]] 作为归纳原理，对 i 进行分类讨论，把 i 替换为 #[#strong[⟦pn⟧]]，其中 #[#strong[pn]] 是基类型 #[#strong[ℕ × ℕ]] 的任意值。然后我们对 #[#strong[pn]] 进行分类讨论，得到一个偶对 #[#strong[\(p, n\)]]。最后，我们使用 #[#strong[Int.zero]] 的定义和 #[#strong[Int.add]] 的特征等式化简目标。

= 12.5.2 第二个例子:无序偶对 <section>

Unordered Pair

#[#strong[无序偶对]]是不区分第一和第二分量的偶对。它们通常写作 {a, b}。我们将把 α上的无序偶对的类型 #[#strong[UPair α]] 引入为偶对 #[#strong[\(a, b\)]] 关于「包含相同元素」这一关系的商:

```txt
instance UPair.Setoid (α : Type) : Setoid (α × α) :=
  { r :=
      fun (a₁, b₁) (a₂, b₂) ↦ ({a₁, b₁} : Set α) = ({a₂,
    b₂})
    iseqv :=
      { refl := by simp
        symm := by aesop
        trans := by aesop } }
```

```txt
theorem UPair.Setoid_Iff {α : Type} (a₁ b₁ a₂ b₂ : α) :
    (a₁, b₁) ≈ (a₂, b₂) ↔ ({a₁, b₁} : Set α) = ({a₂, b₂
   }) :=
```

```txt
  by rfl
 def UPair (α : Type) : Type :=
   Quotient (UPair.Setoid α)
很容易证明我们的偶对确实是无序的：
```

= 12.5. 商类型 <3>

```txt
theorem UPair.mk_symm {α : Type} (a b : α) :
    (⟦(a, b)⟧ : UPair α) = ⟦(b, a)⟧ :=
  by
    apply Quotient.sound
    rw [UPair.Setoid_Iff]
    aesop
```

无序偶对的另一种表示是作为基数为 1 或 2 的集合。下面的操作把 #[#strong[UPair α]] 值转换到这种表示:

```txt
def Set_of_UPair {α : Type} : UPair α → Set α :=
  Quotient.lift (fun (a, b) ↦ {a, b})
    (by
       intro ab₁ ab₂ h
       rw [UPair.Setoid_Iff] at *
       exact h)
```

= 12.5.3 通过正规化和子类型化给出的另一种定义 <section>

商类型的每个元素都对应于基类型中一类 ≈-等价的元素。如果存在一种系统方Canonical Representative法，可以为每个 ≈-等价类获得一个#[#strong[典范代表元]]，我们就可以使用子类型而非商，只保留典范代表元并过滤掉其他元素。

考虑上面构造的整数商类型 #[#strong[Int]]。我们观察到 #[#strong[\(7, 0\)]]、#[#strong[\(8, 1\)]]、#[#strong[\(9, 2\)]] 和 \(#[#strong[10, 3\)]] 都表示整数 7，但直观上 #[#strong[\(7, 0\)]] 似乎优于其他表示。若 p 或 n 为 0，我们Canonical就称偶对 #[#strong[\(p, n\)]] 是#[#strong[典范的]]:

```scala
inductive Int.IsCanonical : ℕ × ℕ → Prop where
  | nonpos {n : ℕ} : Int.IsCanonical (0, n)
  | nonneg {p : ℕ} : Int.IsCanonical (p, 0)
```

于是整数由自然数的典范偶对组成:

```txt
def Int : Type :=
  {pn : ℕ × ℕ // Int.IsCanonical pn}
```

显然，每个整数都能以唯一一种方式表示。因此，+ 和 \* 等整数运算必须给出典范Normalization结果。幸运的是，#[#strong[正规化]]自然数偶对很容易:

```txt
def Int.normalize : ℕ × ℕ → ℕ × ℕ
  | (p, n) => if p ≥ n then (p - n, 0) else (0, n - p)
```

```txt
theorem Int.IsCanonical_normalize (pn : ℕ × ℕ) :
    Int.IsCanonical (Int.normalize pn)
```

对于无序偶对，没有显然的#[#strong[正规形式]]，除非总是把较小元素放在前面（或后面）。Linear Order这要求 α 上有一个#[#strong[线性序≤]]:

```txt
def UPair.IsCanonical {α : Type} [LinearOrder α] :
    α × α → Prop
  | (a, b) => a ≤ b
```

```scala
def UPair (α : Type) [LinearOrder α] : Type :=
  {ab : α × α // UPair.IsCanonical ab}
```

回到 #[#strong[Int.IsCanonical]]，我们注意到 #[#strong[\(0, 0\)]] 的典范性有两个证明:可以使用 #[#strong[Int.IsCanonical.nonpos]]，也可以使用 #[#strong[Int.IsCanonical.nonneg]]。这不是问题，因为由证明无关性可知，这些证明必定相等。

= 12.6 新引入的 Lean 构造总结 <lean>

= 声明 <section>

```txt
noncomputable 为不可计算声明添加前缀
```

= 常量 <section>

#[#strong[Classical.choice]] 返回非空类型中某个任意元素的函数

#[#strong[Classical.choose]] 给定一个 ∃ 的证明后返回见证的函数

```txt
Quotient     创建给定集族实例的商类型的函数
Quotient.lift 将一元函数提升到商类型上的函数
Quotient.lift₂ 将二元函数提升到商类型上的函数
Setoid       带有其上的等价关系的类型的类型类
Sort u       层级为 u 的宇宙
Subtype.mk   用于构造子类型值的函数
Subtype.property 从子类型值中提取性质的函数
```

```txt
Subtype.val  从子类型值中提取基值的函数
```

= 12.6. 新引入的 Lean 构造总结 <lean-1>

= 记法 <section>

#[#strong[{x : α \/\/ P\[x\]}]] α 中所有满足 #[#strong[P\[x\]]] 的 x 的子类型≈ 集族上的等价关系（用于商化）#[#strong[Prop Sort 0]] 的缩写#[#strong[Type u Sort \(u + 1\)]] 的缩写

= 定理 <section>

#[#strong[Classical.axiomOfChoice]]

#[#strong[Classical.choose\_spec]]

传统的选择公理

#[#strong[Classical.choose]] 的特征性质

#[#strong[Quotient.exact]]

商类型上的相等蕴含基类型上的 ≈

#[#strong[Quotient.inductionOn]]

#[#strong[Quotient.sound]]

商类型值上的归纳原理

#[#strong[Subtype.eq]]

基类型上的 ≈ 蕴含商类型上的相等

基类型上的相等蕴含子类型的相等
