#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "13. 基本数学结构", is-chapter: true)

在本章中，我们将介绍关于基本数学结构的定义和证明，例如群、域和线性序。

= 13.1 单个二元算子上的类型类 <section>

Group Binary Operator在数学中，群是一个集合 G，配备一个#[#strong[二元算子]]· : $( sans(G) ) times ( sans(G) ) -> ( sans(G) )$ ，并满足下列性质，这些性质称为群公理:

结合律:对所有 $a , b , c in sans(G)$ ，都有 $( a dot b ) dot c = a dot ( b dot c )$ ；

单位元:存在一个元素 $p m b ( e ) in p m b ( G )$ ，使得对所有 $a in G$ ，都有 $( p m b e ) dot ( p m b a ) = ( p m b a ) ;$

逆元:对每个 $a in G$ ，都存在一个记作 $a ^ ( - 1 )$ 的逆元，使得 $a ^ ( - 1 ) dot a = e _ ( circle.tiny )$

Type Class在 Lean 中，群的#[#strong[类型类]]可以定义如下:

```txt
class Group (α : Type) where
  mul        : α → α → α
  one        : α
  inv        : α → α
  mul_assoc  : ∀a b c, mul (mul a b) c = mul a (mul b
   c)
  one_mul    : ∀a, mul one a = a
  mul_left_inv : ∀a, mul (inv a) a = one
```

不过，这并不是官方定义。群是一个更大的#[#strong[代数结构]]层级的一部分。

群运算可以写成乘法形式（使用算子 ∗、单位元 1 和逆元 $a ^ ( - 1 )$ ），也可以写成加法形式（使用算子 +、单位元 0 和逆元 $- a _ ( circle.tiny )$ 。这就是 Lean 为群提供两个类型类的原Multiplicative Additive因:#[#strong[乘法式]]的 #[#strong[Group]] 和#[#strong[加法式]]的 #[#strong[AddGroup]]。它们本质上相同，只是对常量和性质使用不同名称。

任何满足群公理的类型都可以注册为 #[#strong[Group]] 或 #[#strong[AddGroup]]。为说明这一点，我们将定义模 2 整数的类型 #[#strong[Int2]]，它也称为 Z\/2Z 或 $ZZ _ ( 2 )$ ，并把它注册为#[#strong[AddGroup]]。类型 #[#strong[Int2]] 有两个元素:

```txt
inductive Int2 : Type where
  | zero
  | one
```

加法定义如下:

```txt
def Int2.add : Int2 → Int2 → Int2
  | Int2.zero, a        => a
  | Int2.one, Int2.zero => Int2.one
  | Int2.one, Int2.one => Int2.zero
```

为了实例化 #[#strong[AddGroup]]，我们需要提供下列常量和性质:

```txt
            add : α → α → α
           zero : α
            neg : α → α
      add_assoc : ∀a b c, add (add a b) c = add a (add b c)
       zero_add : ∀a, add zero a = a
       add_zero : ∀a, add a zero = a
neg_add_cancel : ∀a, add (neg a) a = zero
          nsmul : ℕ → α → α
          zsmul : ℤ → α → α
```

常量 #[#strong[AddGroup.add]]、#[#strong[AddGroup.zero]] 和 #[#strong[AddGroup.neg]] 分别对应二元算子、单位元和逆元。性质 #[#strong[AddGroup.add\_assoc]]、#[#strong[AddGroup.zero\_add]] 和#[#strong[AddGroup.neg\_add\_cancel]] 对应三个群公理。出于技术原因，我们还必须证明冗余性质 #[#strong[AddGroup.add\_zero]]，并提供 n 重加法的定义 #[#strong[AddGroup.nsmul]] 和#[#strong[AddGroup.zsmul]]。

类型 #[#strong[Int2]] 可以如下注册为群:

```txt
instance Int2.AddGroup : AddGroup Int2 :=
  { add           := Int2.add
    zero          := Int2.zero
    neg           := fun a ↦ a
    add_assoc     :=
      by
        intro a b c
        cases a <;>
```

```verilog
       cases b <;>
       cases c <;>
       rfl
 zero_add       :=
   by
     intro a
     cases a <;>
       rfl
 add_zero       :=
   by
     intro a
     cases a <;>
       rfl
 neg_add_cancel :=
   by
     intro a
     cases a <;>
       rfl
 nsmul         :=
   @nsmulRec Int2 (Zero.mk Int2.zero) (Add.mk
Int2.add)
 zsmul         :=
   @zsmulRec Int2 (Zero.mk Int2.zero) (Add.mk
Int2.add)
     (Neg.mk (fun a ↦ a))
     (@nsmulRec Int2 (Zero.mk Int2.zero) (Add.mk
Int2.add)) }
```

对于 #[#strong[AddGroup.nsmul]] 和#[#strong[AddGroup.zsmul]]，我们使用 #[#strong[mathlib]] 提供的默认定义。

有了上面的类型类实例，我们现在可以写 0、+、- 等记法:

```txt
#reduce Int2.one + 0 - 0 - Int2.one
```

代数层级还包含更多带有一个二元算子的类型类。主要类型类列举如下:

#table(
  columns: 3,
  [类型类], [性质], [例子], [Semigroup], [\*的结合律], [R, Q, Z, N], [Monoid], [带单位元 1 的 Semigroup], [R, Q, Z, N], [LeftCancelSemigroup], [带 c \* a = c \* b → a = b 的 Semigroup], [], [RightCancelSemigroup], [带 a \* c = b \* c → a = b 的 Semigroup], [], [Group], [带逆元 -¹的 Monoid], []
)

ommutative这些结构大多都有#[#strong[交换]]版本（即对所有元素 a、b，都有 a · b = b · a）:#[#strong[CommSemigroup]]、#[#strong[CommMonoid]]、#[#strong[CommGroup]]。这些结构也都有以前缀 #[#strong[Add]] 命名的加法对应物:

#table(
  columns: 3,
  [类型类], [性质], [例子], [AddSemigroup], [+的结合律], [R,Q,Z, N], [AddMonoid], [带单位元 0的 AddSemigroup], [R, Q, Z, N], [AddLeftCancelSemigroup], [带有以下性质的AddSemigroup c + a = c + b → a = b], [R,Q, Z, N], [AddRightCancelSemigroup], [带有以下性质的 AddSemigroup R,Q, Z,N a + c = b + c → a = b], [], [AddGroup], [带逆元 - 的 AddMonoid], [R, Q, Z]
)

尽管加法类型类只是其乘法对应物的副本，但在构造带有多个二元算子的代数结构时，例如环和域，它们至关重要。为了避免重复所有基于乘法类型类的定理和Metaprogram定义，这一复制过程通过#[#strong[元程序]]自动完成。

#[#strong[AddMonoid]] 的一个示例实例是类型 #[#strong[List α]]，其中空列表 #[#strong[\[\]]] 作为零，追加算子 #[#strong[++]] 作为加法:

```verilog
instance List.AddMonoid {α : Type} : AddMonoid (List α)
   :=
  { zero      := []
    add       := fun xs ys ↦ xs ++ ys
    add_assoc := List.append_assoc
    zero_add := List.nil_append
    add_zero := List.append_nil
    nsmul    :=
      @nsmulRec (List α) (Zero.mk [])
        (Add.mk (fun xs ys ↦ xs ++ ys))}
```

我们还可以继续，把带有 #[#strong[\[\]]] 和 #[#strong[++]] 的 #[#strong[List α]] 注册为 #[#strong[AddLeftCancelSemigroup]] 和 #[#strong[AddRightCancelSemigroup]]。

下图展示了其中一些类型类之间的关系。在本图以及后面的图中，从 X 指向 Y的箭头表示「X 从 Y 继承所有常量和性质」。

#image("/images/inline-011.jpg", alt: "")

= 13.2 两个二元算子上的类型类 <section>

加法结构和乘法结构会合并起来，形成两个二元算子上的更复杂结构。其中之Field一是域。域 F 由下列性质定义:

F 在称为加法的算子 + 下构成交换群，单位元为 $0 _ ( circle.tiny )$

F{0} 在称为乘法的算子 ∗ 下构成交换群。

```txt
Distributivity
```

乘法对加法满足#[#strong[分配律]]，即对所有 $a , b , c in F$ ，都有 $a * (b + c) = a * b + a * c$

运行 #[#strong[\#print Field]] 可以显示 #[#strong[Field]] 所需的所有常量和性质。同样，由于其构造方式，这个类型类包含一些冗余的性质和定义。

现在我们将通过为 #[#strong[Int2]] 实例化 #[#strong[Field]] 类型类，来说明 #[#strong[Int2]] 是一个域。首先，我们必须在 #[#strong[Int2]] 上定义乘法:

```txt
def Int2.mul : Int2 → Int2 → Int2
  | Int2.one, a => a
  | Int2.zero, _ => Int2.zero
```

为了把 #[#strong[Int2]] 声明为域，我们可以使用语法 #[#strong[Int2.AddGroup with]]，复用上面定义的实例 #[#strong[Int2.AddGroup]]。余下性质可以如下证明:

```txt
instance Int2.Field : Field Int2 :=
  { Int2.AddGroup with
    one           := Int2.one
    mul           := Int2.mul
    inv           := fun a ↦ a
    add_comm      :=
      by
        intro a b
```

```txt
    cases a <;>
      cases b <;>
      rfl
exists_pair_ne :=
  by
    apply Exists.intro Int2.zero
    apply Exists.intro Int2.one
    simp
zero_mul      :=
  by
    intro a
    rfl
mul_zero      :=
  by
    intro a
    cases a <;>
      rfl
one_mul       :=
  by
    intro a
    rfl
mul_one       :=
  by
    intro a
    cases a <;>
      rfl
mul_inv_cancel :=
  by
    intro a h
    cases a
      apply False.elim
      apply h
      rfl
    · rfl
inv_zero      := by rfl
mul_assoc     :=
  by
```

```txt
    introabc
    casesa <;>
    casesb <;>
    casesc <;>
    rfl
mul_comm     :=
  by
    intro a b
    casesa <;>
     casesb <;>
     rfl
left_distrib :=
  by
    introabc
    casesa <;>
     casesb <;>
     rfl
right_distrib :=
  by
    introabc
    casesa <;>
     casesb <;>
     casesc <;>
     rfl
nnqsmul      :=
nnqsmul_def  :=
  by
    introab
    rfl
qsmul        :=
qsmul_def :=
  by
   introab
   rfl
nnratCast_def :=
  by
    introq
```

```txt
rfl }
```

有了这个类型类实例，我们现在可以使用 1、\*、\/ 等记法:

```lisp
#reduce (1 : Int2) * 0 / (0 - 1)
```

该命令打印 #[#strong[Int2.zero]]。这里的类型标注 #[#strong[: Int2]] 是必要的，用来告诉 Lean 我们想在 #[#strong[Int2]] 中计算，而不是在默认的 ℕ 中计算。我们甚至可以在 #[#strong[Int2]] 中使用任意数字。例如，数字 3 被解释为 #[#strong[1 + 1 + 1]]，这在 #[#strong[Int2]] 中等同于 1:

```lisp
#reduce (3 : Int2)
```

该命令打印 #[#strong[Int2.one]]。

除了 #[#strong[Field]]，还有许多用于带两个二元算子的结构的类型类。主要类型类如下:

#table(
  columns: 3,
  [类型类], [性质], [例子], [Semiring], [带分配律的 Monoid 和 AddCommMonoid], [R,Q, Z, N], [CommSemiring], [带\*交换律的 Semiring], [R, Q, Z, N], [Ring], [带分配律的 Monoid 和 AddCommGroup], [R, Q, Z], [CommRing], [带\*交换律的 Ring], [R, Q, Z], [DivisionRing], [带乘法逆元的 Ring], [R,Q], [Field], [带\*交换律的DivisionRing], [R,Q]
)

下图展示了这些类型类之间的关系。

#image("/images/inline-012.jpg", alt: "")

#[#strong[Field]] 类型类要求性质 $forall a , a / theta = theta _ ( 0 )$ 这只是为了让除法成为#[#strong[全函数]]而采用的Partial Function约定。数学家会把除法视为#[#strong[偏函数]]。以这种方式把偏函数全化并没有什么坏处。

一旦我们用某个具体类型实例化了这些类型类，就可以使用 #[#strong[ring]] 策略来#[#strong[正规化]]包含该类型上算子的项。例如:

$& mono(t h e o r e m) mono(r i n g "_" e x a m p l e) (mono(a b : I n t 2)) : & mono( ( a * b ) and mono(3 = a and 3 + 3 times a and 2 times b + 3 times a times b and 2)) & mono( ( a b and 3)) & mono( ( : :)) & mono( ( b y r i n g))$

该策略可用于任何被声明为域，或更一般地声明为交换半环的类型。

= 13.3 强制转换 <section>

在同一定理中组合来自 ℕ、ℤ、ℚ 和 ℝ 的数时，我们可能想从一个类型#[#strong[强制转换]]到另一个类型。例如，给定一个自然数，我们可能需要把它转换为整数。考虑下面的定理，并注意乘法参数的类型:

```txt
theorem neg_mul_neg_Nat (n : ℕ) (z : ℤ) :
    (- z) * (- n) = z * n :=
  by simp
```

令人惊讶的是，尽管取负 #[#strong[- n]] 并未定义在 #[#strong[n : ℕ]] 上，且 #[#strong[z : ℤ]] 与 #[#strong[n : ℕ]] 的乘法也未定义，但这个陈述并不会导致错误。

诊断命令 #[#strong[\#check neg\_mul\_neg\_Nat]] 会告诉我们发生了什么:

```txt
neg_mul_neg_Nat : ∀ (n : ℕ) (z : ℤ), -z * -↑n = z * ↑n
```

Lean 有一种在必要时引入强制转换的机制，记作 ↑ 或 #[#strong[coe]]。这个强制转换算子可以被设置为在任意类型之间提供隐式转换。许多强制转换已经就位，包括:

#[#strong[coe : ℕ → α]] 将 ℕ 转换到另一个半环 α；

#[#strong[coe : ℤ → α]] 将 ℤ 转换到另一个环 α；

#[#strong[coe : ℚ → α]] 将 ℚ 转换到另一个除环 α。

我们可以提供类型标注来记录意图，或帮助 Lean 判断该在哪里放置强制转换，如下例:

```txt
theorem neg_Nat_mul_neg (n : ℕ) (z : ℤ) :
    (- n : ℤ) * (- z) = n * z :=
  by simp
```

在涉及强制转换的证明中，#[#strong[norm\_cast]] 策略会很方便。它能帮助处理如下代码中的 #[#strong[⊢ m n : ℕ, h : ↑m = ↑n ⊢ m = n]] 这类目标:

```ocaml
theorem Eq_coe_int_imp_Eq_Nat (m n : ℕ)
      (h : (m : ℤ) = (n : ℤ)) :
    m = n :=
  by norm_cast at h
```

类似地，它也能帮助处理如下代码中的目标 #[#strong[⊢ m n : ℕ ⊢ ↑m + ↑n = ↑\(m + n\)]]:

```txt
theorem Nat_coe_Int_add_eq_add_Nat_coe_Int (m n : ℕ) :
    (m : ℤ) + (n : ℤ) = ((m + n : ℕ) : ℤ) :=
  by norm_cast
```

#[#strong[norm\_cast]] 策略依赖于如下定理:

```txt
Nat.cast_add : ∀a b : ℕ, ↑(a + b) = ↑a + ↑b
Int.cast_add : ∀a b : ℤ, ↑(a + b) = ↑a + ↑b
Rat.cast_add : ∀a b : ℚ, ↑(a + b) = ↑a + ↑b
```

= 13.4 正规化策略 <section>

代数策略 #[#strong[ring]] 以及强制转换策略 #[#strong[norm\_cast]] 通过正规化工作:它们重写表Syntactically Equal达式，希望所得结果#[#strong[语法等价]]，此时等式便显然可证。与 #[#strong[rw]] 和#[#strong[simp]] 一样，当它们取得了一些进展但未能完全证明目标时，会产生一个子目标。

可选参数 #[#strong[position]] 与重写策略中的相同（第 3.5 节）。

#[#strong[ring]]

```txt
ring [at position]
```

#[#strong[ring]] 策略通过正规化表达式并对结果进行语法比较，证明交换环和半环（例如ℕ、ℤ、ℚ 和 ℝ）上的等式。

#[#strong[norm\_cast]]

```python
norm_cast [at position]
```

#[#strong[norm\_cast]] 策略把强制转换向表达式外侧移动，作为一种化简形式。

= 13.5 列表、多重集和有限集 <section>

在前几章中，我们已经见过许多使用列表的例子。但在给出新定义或陈述新定MultisetFinite Set理时，我们也应该考虑其他选择，例如#[#strong[多重集]]和#[#strong[有限集]]。

考虑下面的定义，它基于第 5.8 节中引入的二叉树:

```ruby
def List.elems : Tree ℕ → List ℕ
  | Tree.nil       => []
  | Tree.node a l r => a :: List.elems l ++ List.elems r
```

该函数返回树中出现的所有元素组成的列表。它按从左到右的顺偶对树进行Depth First#[#strong[深度优先]]遍历。但对某些应用而言，我们可能并不关心元素顺序。

这正是多重集派上用场的地方。对于多重集，我们有 #[#strong[{3, 2, 1, 2} = {1, 2, 2, 3}]] , 而两个列表#[#strong[\[3, 2, 1, 2\]]] 和 #[#strong[\[1, 2, 2, 3\]]] 是不同的。多重集Quotient Type被定义为列表在重排下的#[#strong[商类型]]。我们可以用多重集如下重做上面的定义:

= 13.6. 序类型类 <section>

```scala
def Multiset.elems : Tree ℕ → Multiset ℕ
  | Tree.nil        => ∅
  | Tree.node a l r =>
    {a} ∪ Multiset.elems l ∪ Multiset.elems r
```

使用 这个定义 ，我们可 以证明 #[#strong[Multiset.elems t = Multiset.elems \(mirror t\)]]，而 #[#strong[List.elems t = List.elems \(mirror t\)]] 一般并不成立。

对某些应用而言，我们可能还想更进一步:不仅忽略顺序，也忽略每个元素在树中出现了多少次，只区分出现与未出现。这正是有限集，或者说 finset 派上用场的地方。在有限集上，我们有 #[#strong[{3, 2, 1, 2} = {1, 2, 3}]]。有限集被定义为不含任何重复元素的多重集的子类型。（另一种可能的定义是把它定义为有限集合的子类型。）我们可以用有限集如下重做上面的定义:

```scala
def Finset.elems : Tree ℕ → Finset ℕ
  | Tree.nil        => ∅
  | Tree.node a l r => {a} ∪ Finset.elems l ∪
   Finset.elems r
```

对于列表和多重集，Lean 提供了求和与求积算子，用来把所有元素相加或相乘。以下前两个命令打印 9，后两个命令打印 24:

```asm
#eval List.sum [2, 3, 4]
#eval Multiset.sum ({2, 3, 4} : Multiset ℕ)
```

```asm
#eval List.prod [2, 3, 4]
#eval Multiset.prod ({2, 3, 4} : Multiset ℕ)
```

这些算子要求元素类型被声明为 #[#strong[AddMonoid]] 的实例（用于求和）或 #[#strong[Monoid]] 的实例（用于求积）。#[#strong[Multiset]] 版本还要求声明 #[#strong[AddCommMonoid]] 或 #[#strong[CommMonoid]]的实例，因为结果不能依赖于元素相加或相乘的顺序。

= 13.6 序类型类 <1>

Order上面引入的许多结构都可以带有序。例如，自然数上我们熟悉的序可以定义为

```txt
inductive Nat.le : ℕ → ℕ → Prop where
  | refl : ∀a : ℕ, Nat.le a a
  | step : ∀a b : ℕ, Nat.le a b → Nat.le a (b + 1)
```

Linear Order Total Order这是#[#strong[线性序]]的一个例子。线性序（或#[#strong[全序]]）是一个二元关系 ≤，使得对所有 a、b 和c，下列性质成立:

自反性:a ≤ a；

传递性:如果 $a <= b$ 且 $b <= c$ ，则 $a <= c ;$ c；

反对称性:如果 $a <= b$ 且 $b <= a$ ，则 $a = b$ ；

完全性: $a <= b$ 或 $b <= a _ ( circle.tiny )$

Partial Order

如果一个关系具有前三个性质，它就是#[#strong[偏序]]。一个例子是集合、有限集或多重集上Preorder的子集关系 $subset.eq$ 如果一个关系具有前两个性质，它就是#[#strong[预序]]。一个例子是按长度比较列表。

在 Lean 中，不同类型的序对应不同的类型类:#[#strong[LinearOrder]]、#[#strong[PartialOrder]]和 #[#strong[Preorder]]。#[#strong[Preorder]] 类有一个常量和两个性质:

```txt
       le : α → α → Prop
 le_refl : ∀a : α, le a a
le_trans : ∀a b c : α, le a b → le b c → le a c
```

#[#strong[PartialOrder]] 类还有额外性质

```txt
le_antisymm : ∀a b : α, le a b → le b a → a = b
```

而 #[#strong[LinearOrder]] 还有额外性质

```txt
le_total : ∀a b : α, le a b ∨ le b a
```

我们可以如下声明 #[#strong[List α]] 上按列表长度比较的预序:

```ocaml
instance List.length.Preorder {α : Type} : Preorder (
   List α) :=
  { le := fun xs ys ↦ List.length xs ≤ List.length ys
    lt := fun xs ys ↦ List.length xs < List.length ys
    le_refl :=
      by
        intro xs
        apply Nat.le_refl
    le_trans :=
      by
        intro xs ys zs
        exact Nat.le_trans
    lt_iff_le_not_ge :=
      by
        intro a b
        exact Nat.lt_iff_le_not_le }
```

Complete Lattice

我们在第 11 章讨论过的#[#strong[完备格]]被形式化为另一个类型类 #[#strong[CompleteLattice]]，它扩展了 #[#strong[PartialOrder]]。


$ ( mono(P r e o r d e r) l o n g l e f t a r r o w mono(P a r t i a l o r d e r) l o n g l e f t a r r o w mono(L i n e a r O r d e r) ) ( quad inter.big ) ( quad mono(C o m p l e t e L a t t i c e) ) $


最后，Lean 提供了结合序与代数结构的类型类:#[#strong[OrderedCancel]]-#[#strong[CommMonoid]]、#[#strong[OrderedCommGroup]]、#[#strong[OrderedSemiring]]、#[#strong[LinearOrdered]]-#[#strong[Semiring]]、#[#strong[LinearOrderedCommRing]]、#[#strong[LinearOrderedField]]。所 有 这 些 数Monotonicity Rule Cancellation Rule学结构都通过#[#strong[单调性规则]]（例如 #[#strong[a ≤ b → c ≤ d → a + c ≤ b + d]]）和#[#strong[消去规则]]（例如#[#strong[c + a ≤ c + b → a ≤ b]]），把 ≤ 和 \< 与常量 0、1、+ 和 \* 联系起来。

= 13.7 新引入的 Lean 构造总结 <lean>

#[#strong[记法]]

↑

强制转换算子 #[#strong[coe]]

#[#strong[策略]]

正规化强制转换

正规化环表达式
