#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "14. 有理数与实数", is-chapter: true)

Inductive Type

在前几章中，我们已经看到如何把自然数 ℕ 定义为#[#strong[归纳类型]]，以及如何把整数Quotient ℤ 定义为 #[#strong[ℕ × ℕ]] 上的商。在本章中，我们回顾有理数 ℚ 和实数 ℝ 的构造。这些构造Subtype用到的工具是归纳类型、#[#strong[子类型]]和商。

下面的过程可用于构造具有特定性质的类型:

+ 创建一个足够大的新类型，使其能够表示所有元素，但表示方式不必唯一。
+ 对这种表示取商，按需把元素等同起来。

Quotient Type

+ 通过从#[#strong[基类型]]提升函数，在#[#strong[商类型]]上定义算子，并证明它们与商关系兼容。我们在第 12.5.1 节使用这种方法构造了类型 $"乙" 。$ 它也可用于 ℚ 和 $RR _ ( Omega )$

= 14.1 有理数 <section>

Rational Number

#[#strong[有理数]]是可以表示为整数 n 和 d 之分数 $n / d$ 的数，其中 $d != 0$

```txt
structure Fraction where
  num           : ℤ
  denom         : ℤ
  denom_Neq_zero : denom ≠ 0
     Numerator  Denominator
```

数 n 称为#[#strong[分子]]，数 d 称为#[#strong[分母]]。有理数作为分数的表示并不唯一。例如，有理数 1\/2、2\/4 和 −1\/−2 都相等。这种分数表示将作为我们要取商的基类型。

若两个分数 $n _ ( 1 ) / d _ ( 1 )$ 和 $n _ ( 2 ) / d _ ( 2 )$ 的分子与分母之比相同，即 $p m b ( n ) _ ( 1 ) * p m b ( d ) _ ( 2 ) = p m b ( n ) _ ( 2 ) * p m b ( d ) _ ( 1 )$ ，它们就表示同一个有理数。为了按此关系构造类型 #[#strong[Fraction]] 上的商，我们要证明该关Equivalence Relation Type Class系是#[#strong[等价关系]]。这可以通过把 #[#strong[Fraction]] 声明为 #[#strong[Setoid 类型类]]的实例来实现:

#[#strong[namespace Fraction]]

```txt
instance Setoid : Setoid Fraction :=
  { r :=
      fun a b : Fraction ↦ num a * denom b = num b *
   denom a
    iseqv :=
      { refl := by aesop
        symm := by aesop
        trans :=
         by
            intro a b c heq_ab heq_bc
           apply Int.eq_of_mul_eq_mul_right (
   denom_Neq_zero b)
           calc
             num a * denom c * denom b
              = num a * denom b * denom c :=
               by ac_rfl
               = num b * denom a * denom c :=
                by rw [heq_ab]
               = num b * denom c * denom a :=
               by ac_rfl
               = num c * denom b * denom a :=
               by rw [heq_bc]
               = num c * denom a * denom b :=
               by ac_rfl } }
```

```txt
theorem Setoid_Iff (a b : Fraction) :
    a ≈ b ↔ num a * denom b = num b * denom a :=
  by rfl
```

```txt
end Fraction
```

于是我们可以把有理数类型定义为该集族上的商:

```ocaml
def Rat : Type :=
  Quotient Fraction.Setoid
```

为了定义零、一、加法、乘法以及其他运算，我们先在 #[#strong[Fraction]] 类型上定义它们。要将两个分数相加，我们把它们转换为同分母形式，并把分子相加。最容易使用的公分母就是两个分母的乘积:

#[#strong[namespace Fraction]]

= 14.1. 有理数 <1>

```txt
instance Add : Add Fraction :=
  { add := fun a b : Fraction ↦
     { num             := num a * denom b + num b *
   denom a
        denom          := denom a * denom b
        denom_Neq_zero := by simp [denom_Neq_zero] } }
```

我们把这些运算注册为 #[#strong[Add]] 等语法型类型类的实例，以便能在 #[#strong[Fraction]] 上使用 + 等方便的记法。类似地，我们把零定义为 #[#strong[0 := 0\/1]]，把一定义为#[#strong[1 := 1\/1]]，并把乘法定义为分子与分母分别相乘。

为了把这些运算提升到有理数类型 #[#strong[Rat]] 上，我们必须证明它们与 ≈ #[#strong[兼容]]:

```txt
@[simp] theorem add_num (a b : Fraction) :
    num (a + b) = num a * denom b + num b * denom a :=
  by rfl

@[simp] theorem add_denom (a b : Fraction) :
    denom (a + b) = denom a * denom b :=
  by rfl

theorem Setoid_add {a a' b b' : Fraction} (ha : a ≈ a')
      (hb : b ≈ b') :
    a + b ≈ a' + b' :=
  by
    simp [Setoid_Iff, add_denom, add_num] at *
    calc
      (num a * denom b + num b * denom a)
          * (denom a' * denom b')
      = num a * denom a' * denom b * denom b'
        + num b * denom b' * denom a * denom a' :=
        by grind
        = num a' * denom a * denom b * denom b'
            + num b' * denom b * denom a * denom a' :=
        by simp [*]
      _ = (num a' * denom b' + num b' * denom a')
            * (denom a * denom b) :=
        by grind
end Fraction end Fraction
```

然后我们可以使用 #[#strong[Quotient.lift]]\(₂\) 定义 #[#strong[Rat]] 上的运算，并实例化相关的语法型类型类，例如

```txt
namespace Rat
```

```txt
instance Add : Add Rat :=
  { add := Quotient.lift₂ (fun a b : Fraction ↦ mk (a +
   b))
      (by
         intro a b a' b' ha hb
         apply Quotient.sound
         exact Fraction.Setoid_add ha hb) }
```

```txt
end Rat
```

从这里开始，我们可以继续证明让 #[#strong[Rat]] 成为 #[#strong[Field]] 实例所需的所有性质。

#[#strong[有理数的另一种定义]] 在 #[#strong[mathlib]] 中，有理数采用另一种方法定义。类型 #[#strong[Rat]] 被Coprime定义为 #[#strong[Fraction]] 的子类型，要求分母为正，并且分子与分母#[#strong[互质]]（即除了 1 和 −1外没有公因子）:

```scala
def Rat.IsCanonical (a : Fraction) : Prop :=
  Fraction.denom a > 0
  ∧ Nat.Coprime (Int.natAbs (Fraction.num a))
      (Int.natAbs (Fraction.denom a))

def Rat : Type :=
  {a : Fraction // Rat.IsCanonical a}
```

这是第 12.5.3 节所述一般策略的一个实例。采用这种方法时，不需要商，计算更Syntactically Equal Normalize高效，并且更多性质会成为在计算意义下的#[#strong[语法等价]]。缺点是，由于需要#[#strong[正规化]]分数，函数定义会变得更复杂。

= 14.2 实数 <section>

有些有理数序列看起来会收敛，因为序列中的数彼此越来越接近，但它们并不收敛到某个有理数。序列


$ a_(0) & = 1 a_(1) & = 1.4 a_(2) & = 1.41 a_(3) & = 1.414 a_(4) & = 1.4142 & v d o t s $


就是这样的序列，其中 a 是满足 $a _ ( n )$ $a _ ( n ) ^ ( 2 ) < 2$ 且小数点后有 n 位的最大数。它看起来会收敛，因为每个 $a _ ( n )$ 与后续任何数的距离至多为 $1 0 ^ ( - n )$ ，但其极限是 $( sqrt(2) ) in.not QQ _ ( circle.tiny )$ 。在这个Completion意义上，有理数是不完备的，而实数是它们的#[#strong[完备]] $"化" 。$ 为了构造实数，我们需要填补这些看起来会收敛但并不收敛的序列所揭示出的空隙。Cauchy Sequence

#[#strong[柯西序列]]捕捉了「看起来会收敛」的序列这一概念。若对任意 $epsilon > 0$ ，都存在一个 $N in NN$ ，使得对所有 $m >= N$ ，都有 $| a _ ( N ) - a _ ( m ) | < epsilon$ ，则序列 $a _ ( 0 ) , a _ ( 1 ) , dots.h$ . 是柯西序$"列" 。$ 换言之，无论我们把 ε 选得多小，总能在序列中找到一个点，从该点开始，所有后续数的偏离都小于 $epsilon _ ( 0 )$

我们把有理数序列形式化为函数 $sans(f) : NN -> QQ$ ，并用 #[#strong[abs]] 表示绝对值 $| | circle.tiny$ 这给出了柯西序列的如下 Lean 定义:

$& ( sans(d e f) quad mono(I s C a u c h y S e q) quad ( sans(f) quad : quad sans(N) quad -> quad sans(0) ) quad : quad sans(P r o p) quad : = ) & ( quad forall sans(epsilon) quad > quad sans(0) , quad exists sans(N) , quad forall sans(m) quad >= quad sans(N) , quad sans(a b s) quad ( sans(f) quad sans(N) quad "_" sans(f) quad sans(m) ) quad < quad sans(epsilon) )$

并非每个序列都是柯西序列:

```ocaml
theorem id_Not_CauchySeq :
    ¬ IsCauchySeq (fun n : ℕ ↦ (n : ℚ)) :=
  by
    rw [IsCauchySeq]
    intro h
    cases h 1 zero_lt_one with
    | intro i hi =>
      have hi_succi :=
        hi (i + 1) (by simp)
      simp at hi_succi
```

我们把柯西序列类型定义为一个子类型:

```txt
def CauchySeq : Type :=
  {f : ℕ → ℚ // IsCauchySeq f}
```

有一个从 #[#strong[CauchySeq]] 中提取实际序列的辅助函数会很方便:

```txt
def seqOf (f : CauchySeq) : ℕ → ℚ :=
  Subtype.val f
```

该构造的基本思想是用柯西序列表示实数。每个柯西序列都表示以它为极限的实数；例如，序列 $a _ ( n ) = 1 / n$ 表示实数 0，而序列 1, 1.4, 1.41, …表示实数 $sqrt(2) circle.tiny$

两个不同的柯西序列可以表示同一个实数；例如，序列 $a _ ( n ) = 1 / n$ 和常序列 $b _ ( eta ) = 0$都表示 $0 _ ( circle.tiny )$ 因此，我们需要对表示同一实数的序列取商。当两个序列的差收敛到零时，它们表示同一个实数:

```txt
namespace CauchySeq
```

```txt
instance Setoid : Setoid CauchySeq :=
{ r :=
    fun f g : CauchySeq ↦
      ∀ε > 0, ∃N, ∀m ≥ N, abs (seqOf f m - seqOf g m) <
   ε
  iseqv :=
    { refl :=
        by
          intro f ε hε
          apply Exists.intro 0
          aesop
      symm :=
        by
          intro f g hfg ε hε
          cases hfg ε hε with
          | intro N hN =>
            apply Exists.intro N
            intro m hm
            rw [abs_sub_comm]
            apply hN m hm
      trans :=
        by
          intro f g h hfg hgh ε hε
          cases hfg (ε / 2) (by linarith) with
          | intro N₁ hN₁ =>
```

= 14.2. 实数 <1>

```verilog
cases hgh (ε / 2) (by linarith) with
| intro N₂ hN₂ =>
  apply Exists.intro (max N₁ N₂)
  intro m hm
  calc
    abs (seqOf f m - seqOf h m)
    ≤ abs (seqOf f m - seqOf g m)
      + abs (seqOf g m - seqOf h m) :=
      by apply abs_sub_le
    < ε / 2 + ε / 2 :=
    add_lt_add (hN₁ m (le_of_max_le_left hm

      (hN₂ m (le_of_max_le_right hm))
   = ε :=
    by simp } }
```

```txt
theorem Setoid_iff (f g : CauchySeq) :
    f ≈ g ↔
    ∀ε > 0, ∃N, ∀m ≥ N, abs (seqOf f m - seqOf g m) < ε
   :=
  by rfl
```

```txt
end CauchySeq
```

使用这个 #[#strong[Setoid]] 实例，我们现在可以定义实数:

```scala
def Real : Type :=
  Quotient CauchySeq.Setoid
```

与有理数一样，我们需要定义零、一、加法、乘法以及其他算子。我们先在#[#strong[CauchySeq]] 上定义它们，然后再提升到 #[#strong[Real]]。对于常量 0 和1，我们可以简单地把它们定义为常序列。任何常序列都是柯西序列:

```ocaml
namespace CauchySeq
def const (q : ℚ) : CauchySeq :=
  Subtype.mk (fun _ : ℕ ↦ q)
    (by
       rw [IsCauchySeq]
       intro ε hε
       aesop)
```

```txt
    end CauchySeq
                 Syntactic
我们可以为 Real 声明语法型类型类 Zero 和 One 的实例：
```

```txt
instance Zero : Zero Real :=
  { zero := ⟦CauchySeq.const 0⟧ }
```

```yaml
instance One : One Real :=
  { one := ⟦CauchySeq.const 1⟧ }
```

定义实数的加法需要稍多一些工作。我们通过逐项相加序列元素来定义柯西序列上的加法:

```txt
namespace CauchySeq
instance Add : Add CauchySeq :=
  { add := fun f g : CauchySeq ↦
      Subtype.mk (fun n : ℕ ↦ seqOf f n + seqOf g n)
   sorry }
```

这个定义要求证明:在 f 和 g 是柯西序列的前提下，结果也是柯西序列。该证明很长，上面用 #[#strong[sorry]] 代替。

接下来，我们需要说明这个加法与 ≈ 兼容:

```txt
theorem Setoid_add {f f' g g' : CauchySeq} (hf : f ≈ f')
      (hg : g ≈ g') :
    f + g ≈ f' + g' :=
  by
    intro ε₀ hε₀
    simp
    cases hf (ε₀ / 2) (by linarith) with
    | intro Nf hNf =>
      cases hg (ε₀ / 2) (by linarith) with
      | intro Ng hNg =>
        apply Exists.intro (max Nf Ng)
        intro m hm
        calc
          abs (seqOf (f + g) m - seqOf (f' + g') m)
          = abs ((seqOf f m + seqOf g m)
```

= 14.2. 实数 <2>

```txt
  - (seqOf f' m + seqOf g' m)) :=
  by rfl
 = abs ((seqOf f m - seqOf f' m)
    + (seqOf g m - seqOf g' m)) :=
 by
    have arg_eq :
      seqOf f m + seqOf g m
       - (seqOf f' m + seqOf g' m) =
      seqOf f m - seqOf f' m
       + (seqOf g m - seqOf g' m) :=
      by linarith
    rw [arg_eq]
_ ≤ abs (seqOf f m - seqOf f' m)
    + abs (seqOf g m - seqOf g' m) :=
  by apply abs_add_le
 < ε₀ / 2 + ε₀ / 2 :=
  add_lt_add (hNf m (le_of_max_le_left hm))
    (hNg m (le_of_max_le_right hm))
_ = ε₀ :=
 by simp
```

```txt
end CauchySeq
```

为了证明 $f + g = f ^ ( ' ) + g ^ ( ' )$ ，给定 $epsilon _ ( circle.tiny ) > 0$ 后，我们必须说明存在一个数 N，使得


$ sans(N m) , sans(m) >= sans(N) -> sans(a b s) ( sans(s e q 0 f) ( sans(f) + sans(g) ) sans(m) - sans(s e q 0 f) ( sans(f) ^ ( s t a r ) + sans(g) ^ ( s t a r ) ) sans(m) ) < epsilon _ ( b u l l e t ) $


为了得到 N，我们使用 $f approx f ^ ( ' )$ 和 $g approx g ^ ( i ) c$ 。等价式 $f approx f ^ ( ' )$ 告诉我们，对任意 $epsilon > 0$都存在一个数 Nf，使得对所有 $sans(m) >= sans(N) sans(f)$ ，都有 $sans(a b s) ( sans(s e q 0 f) sans(f) sans(m) - sans(s e q 0 f) sans(f) ^ ( i n t e r c a l ) sans(m) ) < sans(epsilon) _ ( circle.tiny )$事实 $g approx g ^ ( ' )$ 给出了一个具有类似性质的数 $N _ ( bold(g) _ ( 0 ) )$ 为了最终能完成计算，我们对 $epsilon : =$ $epsilon _ ( upright(e) ) / 2$ 取数 #[#strong[Nf]] 和 $N _ ( bold(g) _ ( o ) )$ 然后选择 N 为 #[#strong[Nf]] 与 #[#strong[Ng]] 的最大值，这样对任意 $frak( m ) >= NN$ 都能得到这些不等式。证明末尾的 #[#strong[calc]] 块建立了:对所有 $frak( m ) >= sans(N)$


$ sans(a b s) ( sans(s e q 0 f) ( sans(f) + sans(g) ) sans(m) - sans(s e q 0 f) ( sans(f) ^ ( sans(i) ) + sans(g) ^ ( sans(i) ) ) sans(m) ) < epsilon _ ( circle.tiny ) $


证明了柯西序列上的加法与 ≈ 兼容之后，我们就可以在 #[#strong[Real]] 上定义加法:

#[#strong[namespace Real]]

```txt
instance Add : Add Real :=
{ add := Quotient.lift₂ (fun a b : CauchySeq ↦ ⟦a + b⟧)
```

```txt
(by
   intro a b a' b' ha hb
   apply Quotient.sound
   exact CauchySeq.Setoid_add ha hb) }
```

我们可以继续用这种方式定义乘法和其他算子。总之，实数被定义为柯西序列上的商，而柯西序列又被定义为 #[#strong[ℕ → ℚ]] 的子类型。

#[#strong[实数的另一种定义]] 在 #[#strong[mathlib]] 中，实数的构造本质上如上所述。一些定义以更一般的方式陈述，以允许构造其他代数结构，例如 p-进数 \[18\]。

另一种方式是使用#[#strong[戴德金分割]]定义实数。此时，数 #[#strong[r : ℝ]] 被表示为满足 #[#strong[x \< r]]的数 #[#strong[x : ℚ]] 的集合。另一个不依赖于 ℚ 的替代方案是使用二进制序列 #[#strong[ℕ → Bool]] 定义 ℝ。序列的元素表示该数的各位数字。如果我们只需要实区间 \[0, 1\]，这种方式特别好用。

= 14.3 最后的勉励 <section>

我们现在已经来到本指南的结尾。你现在已经了解了#[#strong[交互式定理证明]]中的基础理论和技术，以及一些应用领域。虽然我们使用的是 Lean，但你学到的内容应该可以迁移到其他系统，尤其是那些基于简单类型论或依值类型论的系统。你也应当能够阅读该领域的大多数科研论文。

即使你不选择以定理证明为职业，作者们也希望你能把#[#strong[证明助手]]带在身边，并在合适时使用它们:或是因为它们高度可信，或是因为它们便于跟踪复杂的证明目标。

如果你继续使用 Lean，合乎自然的下一步是熟悉 #[#strong[mathlib]] 及其文档。如果你在课堂环境之外使用 Lean，那么你经常会发现自己需要查找定义和定理。你一定会发现#[#strong[\#find]] 命令很有用。1 而且大多数 Lean 用户都会使用 Lean Zulip 聊天。2

= 14.4 新引入的 Lean 构造总结 <lean>

= 诊断命令 <section>

#[#strong[\#find]] 通过模式匹配查找定义或定理

1#link("https://leanprover-community.github.io/mathlib4_docs/Mathlib/Tactic/Find.html")[https:\/\/leanprover-community.github.io\/mathlib4\_docs\/Mathlib\/Tactic\/ Find.html]

2#link("https://leanprover.zulipchat.com/")[https:\/\/leanprover.zulipchat.com\/]

= 参考文献 <section>

\[1\] The Lean 4 Manual. 2021. #link("https://leanprover.github.io/lean4/doc/")[https:\/\/leanprover.github.io\/lean4\/doc\/].

\[2\] J. Avigad, L. de Moura, S. Kong, and S. Ullrich. Theorem Proving in Lean 4. 2021. #link("https://leanprover.github.io/theorem_proving_in_lean4/")[https:\/\/leanprover.github.io\/theorem\_proving\_in\_lean4\/].

\[3\] J. Avigad, L. de Moura, and J. Roesch. Programming in Lean. 2016.

\[4\] H. P. Barendregt, W. Dekkers, and R. Statman. Lambda Calculus with Types. Perspectives in logic. Cambridge University Press, 2013.

\[5\] K. Buzzard, J. Commelin, and P. Massot. Formalising perfectoid spaces. In J. Blanchette and C. Hritcu, editors, CPP 2020, pages 299–312. ACM, 2020.

\[6\] M. Carneiro. The type theory of Lean. MSc thesis, Carnegie Mellon University, 2019. #link("https://github.com/digama0/lean-type-theory/releases/download/v1.0/main.pdf")[https:\/\/github.com\/digama0\/lean-type-theory\/releases\/download\/v1.0\/main.pdf].

\[7\] G. Gonthier. Formal proof—the Four-Color Theorem. Notices AMS, 55\(11\):1382–1393, 2008. #link("https://www.ams.org/notices/200811/tx081101382p.pdf")[https:\/\/www.ams.org\/notices\/200811\/tx081101382p.pdf].

\[8\] G. Gonthier, A. Asperti, J. Avigad, Y. Bertot, C. Cohen, F. Garillot, S. L. Roux, A. Mahboubi, R. O’Connor, S. O. Biha, I. Pasca, L. Rideau, A. Solovyev, E. Tassi, and L. Théry. A machine-checked proof of the Odd Order Theorem. In S. Blazy, C. Paulin-Mohring, and D. Pichardie, editors, ITP 2013, volume 7998 of Lecture Notes in Computer Science, pages 163–179. Springer, 2013. #link("https://hal.inria.fr/hal-00816699/document")[https:\/\/hal.inria.fr\/hal-00816699\/document].

\[9\] K. Gopinathan and I. Sergey. Certifying certainty and uncertainty in approximate membership query structures. In S. K. Lahiri and C. Wang, editors, CAV 2020, Part II, volume 12225 of Lecture Notes in Computer Science, pages 279–303. Springer, 2020. #link("https://arxiv.org/abs/2004.13312")[https:\/\/arxiv.org\/abs\/2004.13312].

\[10\] R. Gu, Z. Shao, H. Chen, X. N. Wu, J. Kim, V. Sjöberg, and D. Costanzo. CertiKOS: An extensible architecture for building certified concurrent OS kernels. In K. Keeton and T. Roscoe, editors, OSDI 2016, pages 653–669. USENIX Association, 2016. #link("https://www.usenix.org/system/files/conference/osdi16/osdi16-gu.pdf")[https:\/\/www.usenix.org\/system\/files\/conference\/osdi16\/osdi16-gu.pdf].

\[11\] T. C. Hales, M. Adams, G. Bauer, D. T. Dang, J. Harrison, T. L. Hoang, C. Kaliszyk, V. Magron, S. McLaughlin, T. T. Nguyen, T. Q. Nguyen, T. Nipkow, S. Obua, J. Pleso, J. Rute, A. Solovyev, A. H. T. Ta, T. N. Tran, D. T. Trieu, J. Urban, K. K. Vu, and R. Zumkeller. A formal proof of the Kepler conjecture. CoRR, abs\/1501.02155, 2015. #link("http://arxiv.org/abs/1501.02155")[http:\/\/arxiv.org\/abs\/1501.02155].

\[12\] J. Harrison. Formal verification at Intel. In LICS 2003, pages 45–54. IEEE Computer Society, 2003. #link("https://ieeexplore.ieee.org/document/1210044")[https:\/\/ieeexplore.ieee.org\/document\/1210044].

\[13\] J. Harrison, J. Urban, and F. Wiedijk. History of interactive theorem proving. In J. H. Siekmann, editor, Computational Logic, volume 9 of Handbook of the History of Logic, pages 135–214. Elsevier, 2014. #link("https://www.cl.cam.ac.uk/~jrh13/papers/joerg.pdf")[https:\/\/www.cl.cam.ac.uk\/~jrh13\/papers\/joerg.pdf].

\[14\] G. Klein, J. Andronick, K. Elphinstone, G. Heiser, D. Cock, P. Derrin, D. Elkaduwe, K. Engelhardt, R. Kolanski, M. Norrish, T. Sewell, H. Tuch, and S. Winwood. seL4: Formal verification of an operating-system kernel. Commun. ACM, 53\(6\):107–115, 2010. #link("https://www.researchgate.net/profile/Gernot_Heiser/publication/220910193_SeL4_Formal_verification_of_an_OS_kernel/links/09e4150f00292a0329000000/SeL4-Formal-verification-of-an-OS-kernel.pdf")[https:\/\/www.researchgate.net\/profile\/Gernot\_Heiser\/]publication\/220910193\_SeL4\_Formal\_verification\_of\_an\_OS#link("https://www.researchgate.net/profile/Gernot_Heiser/publication/220910193_SeL4_Formal_verification_of_an_OS_kernel/links/09e4150f00292a0329000000/SeL4-Formal-verification-of-an-OS-kernel.pdf")[kernel\/links\/09e4150f00292a0329000000\/SeL4-Formal-verification-of-an-OS-kernel.pdf].

\[15\] D. E. Knuth. The TEXbook. Addison-Wesley, 1986.

\[16\] R. Kumar, M. O. Myreen, M. Norrish, and S. Owens. CakeML: A verified implementation of ML. In S. Jagannathan and P. Sewell, editors, POPL 2014, pages 179–192. ACM, 2014. #link("https://cakeml.org/popl14.pdf")[https:\/\/cakeml.org\/popl14.pdf].

\[17\] X. Leroy. A formally verified compiler back-end. J. Automated Reasoning, 43\(4\):363–446, 2009. #link("https://arxiv.org/pdf/0902.2137.pdf")[https:\/\/arxiv.org\/pdf\/0902.2137.pdf].

\[18\] R. Y. Lewis. A formal proof of Hensel’s lemma over the p-adic integers. In A. Mahboubi and M. O. Myreen, editors, CPP 2019, pages 15–26. ACM, 2019. #link("https://arxiv.org/pdf/1909.11342.pdf")[https:\/\/arxiv.org\/pdf\/1909.11342.pdf].

\[19\] J. Limperg and A. H. From. Aesop: White-box best-first proof search for Lean. In B. Pientka and S. Zdancewic, editors, CPP ’23. ACM, 2023. #link("https://people.compute.dtu.dk/ahfrom/aesop-camera-ready.pdf")[https:\/\/people.compute.dtu.dk\/ahfrom\/aesop-camera-ready.pdf].

\[20\] A. Lochbihler. Verifying a compiler for Java threads. In A. D. Gordon, editor, ESOP 2010, volume 6012 of Lecture Notes in Computer Science, pages 427–447. Springer, 2010. #link("https://link.springer.com/content/pdf/10.1007/978-3-642-11957-6_23.pdf")[https:\/\/link.springer.com\/content\/pdf\/10.1007\/978-3-642-11957-6\_23.pdf].

\[21\] The mathlib Community. The Lean mathematical library. In J. Blanchette and C. Hrit,cu, editors, CPP 2020, pages 367–381. ACM, 2020. #link("https://arxiv.org/pdf/1910.09336.pdf")[https:\/\/arxiv.org\/pdf\/1910.09336.pdf].

\[22\] R. Nederpelt and H. Geuvers. Type Theory and Formal Proof: An Introduction. Cambridge University Press, 2014.

\[23\] T. Nipkow and G. Klein. Concrete Semantics: With Isabelle\/HOL. Springer, 2014. #link("http://www.concrete-semantics.org/concrete-semantics.pdf")[http:\/\/www.concrete-semantics.org\/concrete-semantics.pdf].

\[24\] B. O’Sullivan, D. Stewart, and J. Goerzen. Real World Haskell. O’Reilly, 2008. #link("http://book.realworldhaskell.org/read/")[http:\/\/book.realworldhaskell.org\/read\/].

\[25\] B. C. Pierce. Types and Programming Languages. MIT Press, 2002.

\[26\] D. M. Russinoff. A mechanically checked proof of correctness of the AMD K5 floating point square root microcode. Formal Methods in System Design, 14\(1\):75–125, 1999. #link("https://link.springer.com/content/pdf/10.1023/A:1008669628911.pdf")[https:\/\/link.springer.com\/content\/pdf\/10.1023\/A:1008669628911.pdf].

\[27\] C. Watt. Mechanising and verifying the WebAssembly specification. In J. Andronick and A. P. Felty, editors, CPP 2018, pages 53–65. ACM, 2018. #link("https://www.cl.cam.ac.uk/~caw77/papers/mechanising-and-verifying-the-webassembly-specification.pdf")[https:\/\/www.cl.cam.ac.uk\/~caw77\/papers\/mechanising-and-verifying-the-webassembly-specification.pdf].
