#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "5. 函数式编程", is-chapter: true)

Typed Functional Programming Inductive Type Proofs by Induction Recursive Function我们将深入探讨#[#strong[带类型函数式编程]]的本质:#[#strong[归纳类型]]、 #[#strong[归纳证明]]、 #[#strong[递归函数]]、Pattern MatchingStructureRecord Type Class#[#strong[模式匹配]]、#[#strong[结构体]]（#[#strong[记录]]）以及#[#strong[类型类]]。这里涵盖的概念在《Lean 4 定理证明》\[2\] 的第 7 到 10 章中有更详细的描述。

= 5.1 归纳类型 <section>

归纳类型模仿了带类型函数式编程语言（如 Haskell、ML、OCaml）中的数据类Sealed Class型。它们也让人联想到 Scala 中的#[#strong[密封类]]。在第 2 章中，我们看到了一些基本的归纳类型:自然数、算术表达式类型以及有限列表。在本章中，我们将重新审视列表并Vector研究二叉树。我们还将简要了解长度为 n 的#[#strong[向量]]，这是一种依值类型。

回想一下作为归纳类型的自然数定义:

```txt
inductive Nat : Type where
  | zero : Nat
  | succ : Nat → Nat
```

这定义了类型 #[#strong[Nat]] 以及两个常量 #[#strong[Nat.zero]] 和 #[#strong[Nat.succ]]，它们被称为构造子。该定义还断言了构造子的一些性质。此外，它还引入了额外的常量，用于在内部支持归纳和递归。

正如我们在第 2.1 节中看到的，归纳类型是一种其成员全部由（且仅由）有限次应用其构造子所构建的值组成的类型。格言:

#[#strong[无杂质]]:类型中不包含除使用构造子可表达的值之外的任何值。

#[#strong[无混淆]]:使用不同构造子组合构建的值是不同的。

对于自然数，「无杂质」意味着不存在无法使用 #[#strong[Nat.zero]] 和 #[#strong[Nat.succ]] 的有限组合来表达的特殊值（如 −1、ε、∞ 或 $o p e r a t o r n a m e * ( N a N j ) _ ( I n j e c t i v e ) ^ ( j )$ 「无混淆」则确保了对于所有 n，#[#strong[Nat.zero]] ≠ #[#strong[Nat.succ n]]，且 #[#strong[Nat.succ]] 是#[#strong[单射]]的。

此外，归纳类型的值总是有限的。无限项


$ mono(N a t "_" s u c c ( N a t "_" s u c c ( N a t "_" s u c c ( N a t "_" s u c c dots.h ) ) )) $


并不是一个值。同样地，也不存在一个值 n 使得 #[#strong[Nat.succ n = n]]，这一点我们将在下文中证明。

归纳类型使用起来非常方便，因为它们支持归纳和递归，且它们的构造子表现良好；但并非所有类型都能定义为归纳类型。特别地，诸如 ℚ（有理数）和 ℝ（实QuotientingSubtyping数）等数学类型需要更复杂的构造，这些构造基于#[#strong[商构造]]和#[#strong[子类型]] $"饮" ,$ 。这将在第 12 和第 14 章中详细说明。

= 5.2 结构归纳 <section>

Structural Induction

#[#strong[结构归纳]]是数学归纳法向任意归纳类型的推广。为了通过对 n 的结构归纳来Base CaseInduction Step证明目标 $sans(n) : sans(N) tack.r sans(P) [ sans(n) ]$ ，只需证明两个子目标，传统上称为#[#strong[基本情况]]和#[#strong[归纳步骤]]:


$ & sans(k):sans(N),sans(i)sans(h):sans(P)[sans(k)] v d a s h s a n s (P)[sans(k)+sans(1)] $


当然，我们也可以写 #[#strong[Nat.zero]] 和 #[#strong[Nat.succ k]] 来代替 0 和 $upright(k) + 1 _ ( circle.tiny )$

通常情况下，情况会更复杂。目标可能包含一些不依赖于 n 的额外假设（例如Q），以及一些依赖于 n 的假设（例如 $sans(R) [ sans(n) ]$ ）。假如我们每种假设各有一个，这就给出了初始目标:


$ sans(h Q) : sans(Q) , sans(n) : sans(N) , sans(h R) : sans(R) [ sans(n) ] tack.r sans(S) [ sans(n) ] $


对 n 进行结构归纳会产生两个子目标:


$ ( sans(h) QQ : QQ , sans(h) RR : sans(R) [ circle.tiny ] tack.r sans(S) [ circle.tiny ] ) ( sans(h) QQ : QQ , sans(k) : sans(N) , mono(i) sans(h) : sans(R) [ sans(k) ] -> sans(S) [ sans(k) ] , sans(h) RR : sans(R) [ sans(k) ast mono(l) ] tack.r sans(S) [ sans(k) ast mono(l) ] ) $


假设 Q 只是简单地从初始目标原封不动地继承下来，而 $sans(R) [ sans(n) ] + sans(S) [ sans(n) ]$ 处理起来几乎就像目标的目的变成了 $sans(R [ n ]) -> sans(S [ n ])$ 。在上面的第一个例子中，令 $sans(P) [ sans(n) ] : = sans(R) [$ $( sans(n) ) ] -> ( sans(S) ) [ ( sans(n) ) ]$ 即可轻松验证这一点。由于这种通用格式非常冗长且几乎不包含额外信息（既然我们已经理解了其工作原理），从现在起，我们将以尽可能简单的形式呈现目标，不带额外假设。

对于列表，给定目标 $sans(x s) : sans(l i s t) sans(a) tack.r sans(P) [ sans(x s) ]$ ，对 #[#strong[xs]] 进行结构归纳得到:


$ sans(F P [ [ ] ]) $



$ sans(y) : frak( a ) , sans(y s) : sans(l i s t) frak( a ) , sans(i h) : sans(P) [ sans(y s) ] tack.r sans(P) [ sans(y) : : sans(y s) ] $


当然，我们也可以写 #[#strong[List.nil]] 和 #[#strong[List.cons y ys]]。这里没有与 y 关联的归纳假设，因为 y 不是列表类型的。

对于算术表达式，基本情况是:


$ mono(i : Z F P [ A E x p . n u m i ]) quad mono(x : S t r i n g - P [ A E x p . v a r x ]) $


归纳步骤是:


$ mono(e _ ( 1 )) mono(e _ ( 2 )) : mono(A E x p) , mono(i h _ ( 1 )) : mono(P [ e _ ( 1 ) ]) , mono(i h _ ( 2 )) : mono(P [ e _ ( 2 ) ]) tack.r mono(P [ A E x p "_" a d d "_" e _ ( "_" ) ]) $



$ mono(e _ ( 1 )) mono(e _ ( 2 )) : mono(A E x p) , mono(i h _ ( 1 )) : mono(P [ e _ ( 1 ) ]) , mono(i h _ ( 2 )) : mono(P [ e _ ( 2 ) ]) tack.r mono(P [ A E x p "_" s u b "_" e _ ( 1 ) "_" e _ ( 2 ) ]) $



$ mono(e _ ( 1 )) mono(e _ ( 2 )) : mono(A E x p) , mono(i h _ ( 1 )) : mono(P [ e _ ( 1 ) ]) , mono(i h _ ( 2 )) : mono(P [ e _ ( 2 ) ]) tack.r mono(P [ A E x p "_" m u l "_" e _ ( 1 ) "_" e _ ( 2 ) ]) $



$ mono(e _ ( 1 )) mono(e _ ( 2 )) : mono(A E x p) , mono(i h _ ( 1 )) : mono(P [ e _ ( 1 ) ]) , mono(i h _ ( 2 )) : mono(P [ e _ ( 2 ) ]) tack.r mono(P [ A E x p "_" d i v e _ ( 1 ) e _ ( 2 ) ]) $


注意关于 $bold(e _ ( z ))$ 和 $bold(e) _ ( z )$ 的两个归纳假设。

通常情况下，结构归纳会为每个构造子产生一个子目标。在每个子目标中，对于我们正在进行归纳的类型的所有构造子参数，归纳假设都是可用的。

给定一个归纳类型 τ，计算子目标的步骤总是相同的:

+ 将 #[#strong[P\[ \]]] 中的空缺替换为应用于新变量（例如 $y : : y s$ 的每个可能的构造子，$"产"$ 生与构造子数量相同的子目标。
+ 将这些新变量（例如 $y 、 y s$ 添加到局部语境中。
+ 为所有类型为 τ 的新变量添加归纳假设。

例如，我们将证明对于所有 $sans(n) : sans(N) , sans(N a t) m a t h i n n e r ( . ) sans(s u c c) sans(n) != sans(n) m a t h i n n e r ( . )$ 我们从一个非形式证明开始:

证明采用对 n 的结构归纳。

情况 0:我们必须证明 $( N a t . S u c c theta ) != theta _ ( 0 )$ 。这遵循归纳类型构造子的「无混淆」性质。

情况 #[#strong[Nat.succ k]]:归纳假设是 $mono(N a t . S u c c k) != mono(k _ ( 0 ))$ 我们必须证明#[#strong[Nat.succ \(Nat.succ k\) ≠ Nat.succ k]]。通过 #[#strong[Nat.succ]] 的单射性，我们得到 $op(" sans(N a t) ") . op(" sans(s u c c) ") ( op(" sans(N a t) ") . op(" sans(s u c c) ") op(" sans(k) ") ) = op(" sans(N a t) ") . op(" sans(s u c c) ") ( op(" sans(N a t) ") . op(" sans(s u c c) ") op(" sans(k) ") )$ #[#strong[k]] 等价于 #[#strong[Nat.succ]] $k = k _ ( 0 )$ 因此，只需证明#[#strong[Nat.succ k≠k]]，这恰好对应于归纳假设。□

请注意此非形式证明的主要特征，你应该在自己的非形式论证中努力复现这些特征:

证明以明确声明我们正在进行的证明类型开始（例如，哪种归纳以及对哪个变量进行归纳）。

各个情况都被清晰地识别出来，并且对于每个情况，都陈述了目标的目的和假设。

明确调用了证明所依赖的关键定理（例如，#[#strong[Nat.succ]] 的单射性）。

现在让我们在 Lean 中完成这个证明:

```txt
theorem Nat.succ_neq_self (n : ℕ) :
    Nat.succ n ≠ n :=
  by
    induction n with
    | zero       => simp
    | succ n' ih =>
      intro hsucc
      apply ih
      apply Nat.succ.inj hsucc
```

这个证明有些刻意，因为它可以用单个 #[#strong[simp]] 调用所取代，但它仍然拥有启发意义。

= 5.3 结构化递归 <section>

Structural Recursion

#[#strong[结构化递归]]是一种递归形式，它允许我们从进行递归的值中剥离出一个构造子。下面的阶乘函数就是结构化递归的:

```txt
def fact : ℕ → ℕ
  | 0    => 0
  | n + 1 => (n + 1) * fact n
```

我们在这里剥离的构造子是 #[#strong[Nat.succ]]（写作 #[#strong[+ 1]]），这样的函数保证在递归停止前只调用自身有限次。例如，#[#strong[fact 12345]] 将调用自身 12345 次。该函数被称为是Terminate#[#strong[终止]]的，这一性质有助于确保逻辑一致性。

在结构化递归中，等式的数量与构造子的数量相同。初学者往往倾向于提供额外的冗余情况，如下例所示:

```txt
def factThreeCases : ℕ → ℕ
  | 0   => 0
  | 1   => 1
  | n + 1 => (n + 1) * factThreeCases n
```

抵制这种诱惑对你最有好处。定义中的情况越多，对其进行推理的工作量就越大。请记住那句格言:「一个好的定义抵得上三个定理」。

对于结构化递归函数，Lean 可以自动证明其终止性。对于更通用的递归模式，终止性检查可能会失败。有时失败是有充分理由的，如下例所示:

```txt
-- fails
def illegal : ℕ → ℕ
```

= 5.4. 模式匹配表达式 <section>

```txt
| n => illegal n + 1
```

如果 Lean 接受这个定义，我们就可以利用它来证明 #[#strong[0 = 1]]，只需从等式 #[#strong[illegal n = illegal n + 1]] 的两边减去 #[#strong[illegal n]]。从 #[#strong[0 = 1]]，我们可以推导出 #[#strong[False]]，再从 #[#strong[False]]，我们可以推导出任何结论。显然，我们不想要这样的结果。

如果我们使用 #[#strong[opaque]] 和 #[#strong[axiom]]，那就没有任何办法了:

```txt
opaque immoral : ℕ → ℕ

axiom immoral_eq (n : ℕ) :
    immoral n = immoral n + 1

theorem proof_of_False :
    False :=
  have hi : immoral 0 = immoral 0 + 1 :=
    immoral_eq 0
  have him :
    immoral 0 - immoral 0 = immoral 0 + 1 - immoral 0 :=
    by rw [←hi]
  have h0eq1 : 0 = 1 :=
    by simp at him
  show False from
    by simp at h0eq1
```

我们更倾向于使用 #[#strong[def]] 而非 #[#strong[opaque]] 和 #[#strong[axiom]] 的另一个原因是，定义的等式可以用于计算。像 #[#strong[rfl]] 这样在计算意义下进行统一的策略，在我们每次引入一个定义时都会变得更强大；而诊断命令 #[#strong[\#eval]] 和 #[#strong[\#reduce]] 也可以用于已定义的常量。

细心的读者会注意到，上面关于阶乘的定义在数学上是错误的:无论参数是什么，#[#strong[fact]] 和 #[#strong[factThreeCases]] 竟然都返回 0。我们确实搞砸了。这些令人尴尬的错误提醒我们要「测试」我们的定义，并「证明」它们的一些性质。虽然有缺陷的公理偶尔会出现，但更常见的是定义未能捕获预想的概念。仅仅因为一个函数被命名为 #[#strong[fact]]，并不意味着它实际上就在计算阶乘。

= 5.4 模式匹配表达式 <1>

模式匹配不仅可以在 #[#strong[def]] 命令的顶层进行，还可以通过 #[#strong[match]] 表达式深入到项的内部。该构造拥有以下通用语法:

$& \#" match " \#" 1 ", dots.h , " 2 "\#" 3 "\#" 4 "\#" 5 "\#" 6 "\#" 7 "\#" 8 "\#" 7 "\#" 8 "\#" 8 "\#" 8 "\#" 8 "\#" 8 "\#" 8 "\#" 1 "\#" 1 "\#" 1 "\#" 1 "\#" 1 "\#" 1 "\#" 1 "\#" 1 "\#" 1 "\#" 1 "\#" 1 "\#" 1 "\# t e x t dots$

该构造让人联想到一些现代编程语言中的 #[#strong[match]]。上述 #[#strong[match]] 表达式的含义如下:

考虑项 项 #[#strong[1,]] . . ., 项 m。

如果它们的形式分别为模式 #[#strong[11,]] . . ., 模式 #[#strong[1m]]，

则得到结果 1。

..

如果它们的形式分别为模式 #[#strong[n1,]] . . ., 模式 #[#strong[nm]]，

则得到结果 n。

模式可以包含变量、构造子和匿名占位符（\_）。表达式结果 i 可以引用相应模式中引入的变量。

下面的函数定义演示了表达式内部模式匹配的语法:

#[#strong[bcount]] 函数计算列表中满足给定谓词 p 的元素数量。该谓词的#[#strong[陪域]]是 #[#strong[Bool]]。Boolean作为一般规则，我们将在程序中使用#[#strong[布尔值]]类型 #[#strong[Bool]]，而在陈述程序性质时使用Proposition#[#strong[命题]]类型 #[#strong[Prop]]。#[#strong[Bool]] 类型的两个值被称为 #[#strong[false]] 和 #[#strong[true]]（以小写字母形式）。

逻辑#[#strong[联结词]]被称为 #[#strong[or]]（中缀:#[#strong[||]]）、#[#strong[and]]（中缀:#[#strong[&&]]）以及 #[#strong[not]]（前缀:!）。

下图展示了 #[#strong[Bool]] 和 #[#strong[Prop]] 的解释:

#image("/images/inline-003.jpg", alt: "")

点代表元素，圆圈代表类型，矩形代表类型的类型，即#[#strong[宇宙]]。我们可以看到，#[#strong[Bool]] 被解释为拥有两个值的集合，而 #[#strong[Prop]] 由无限多个命题（即类型）组成，每个命题都有零个或多个证明（即元素）。我们将在第 6 章中完善这张图。

我们不能对命题（类型为 #[#strong[Prop]]）进行模式匹配，但我们可以使用 #[#strong[if]]–#[#strong[then]] –#[#strong[else]] 来代替。例如，自然数上的 #[#strong[min]] 运算符可以定义如下:

Lean 也允许我们使用 True 和 False，但它们会被隐式地从 Prop 转换为 Bool。我们通常建议避免这种隐式强制转换。遗憾的是，目前没有办法禁用它们。

= 5.5. 结构体 <section>

```txt
def min (a b : ℕ) : ℕ :=
  if a ≤ b then a else b
```

Decidable这需要一个#[#strong[可判定]]（即可执行）的命题。对于 ≤ 来说确实如此:给定具体的参数Type Class（如 #[#strong[35]] 和 #[#strong[49]]），Lean 可以将 #[#strong[35 ≤ 49]] 约化为 #[#strong[True]]。Lean 使用一种称为#[#strong[类型类]]的机制来跟踪可判定性，下文将对此进行解释。

= 5.5 结构体 <1>

Structure Record Lean 提供了定义#[#strong[结构体]]（也称为#[#strong[记录]]）的便捷语法。它们本质上是拥有一些语法糖的非递归、单构造子的归纳类型。

下面的定义引入了一个名为 #[#strong[RGB]] 的结构体，它有三个类型为 ℕ 的字段，分别名为 #[#strong[red]]、#[#strong[green]] 和 #[#strong[blue]]:

```txt
structure RGB where
  red : ℕ
  green : ℕ
  blue : ℕ
```

此定义的效果大致相当于以下命令:

```ocaml
inductive RGB : Type where
  | mk : ℕ → ℕ → ℕ → RGB

def RGB.red : RGB → ℕ
  | RGB.mk r _ _ => r

def RGB.green : RGB → ℕ
  | RGB.mk _ g _ => g

def RGB.blue : RGB → ℕ
  | RGB.mk _ _ b => b
```

我们可以将一个新结构体定义为现有结构体的扩展。下面的定义用第四个字段#[#strong[alpha]] 扩展了 #[#strong[RGB]]:

```txt
structure RGBA extends RGB where
  alpha : ℕ
```

定义结构体的通用语法为:

```txt
structure 结构体名 (参数 1 : 类型 1) . . . (参数 k : 类型 k)
  [extends 结构体1， ...，结构体m] where
```

```txt
字段名 1 : 字段类型 1

字段名 n : 字段类型 n
```

参数参数 1、. . .、参数 k 实际上也是额外的字段，但与字段名 1、. . .、字段名 n不同，它们存储在类型中，作为类型构造子 \(结构体名\) 的参数。

可以使用多种语法来指定值:

```txt
def pureRed : RGB :=
  RGB.mk 0xff 0x00 0x00
```

```txt
def pureGreen : RGB :=
  { red := 0x00
    green := 0xff
    blue := 0x00 }
```

```txt
def semitransparentGreen : RGBA :=
  { pureGreen with
    alpha := 0x7f }
```

#[#strong[semitransparentGreen]] 的定义从 #[#strong[pureGreen]] 中复制了所有值，但显式设置了 #[#strong[alpha]] 字段。

接下来，我们定义一个名为 #[#strong[shuffle]] 的操作:

```txt
def shuffle (c : RGB) : RGB :=
  { red := RGB.green c
    green := RGB.blue c
    blue := RGB.red c }
```

该定义依赖于生成的选择器 #[#strong[RGB.red]]、#[#strong[RGB.green]] 和 #[#strong[RGB.blue]]。除了 #[#strong[RGB.red c]]，我们也可以写成 #[#strong[c.red]]，其他字段同理。有时我们会在 Lean 的输出中看到这种记法，尽管我们自己不使用它。

连续三次应用 #[#strong[shuffle]] 就相当于完全没有应用它:

```python
theorem shuffle_shuffle_shuffle (c : RGB) :
    shuffle (shuffle (shuffle c)) = c :=
  by rfl
```

= 5.6 类型类 <section>

#[#strong[类型类]]是由 Haskell 推广的一种机制，目前存在于多个证明助手中。在 Lean 中，

= 5.6. 类型类 <1>

类型类是一种结合了抽象常量及其性质的结构体类型。2

通过为常量提供具体定义并证明其性质成立，可以将一个类型声明为类型类的Instance。根据类型，Lean 会检索相关的实例。

一个简单的例子是 #[#strong[Inhabited]] 类型类，它只需要一个常量 #[#strong[Inhabited.default]]，而不需要任何性质:

$( mono(c l a s s quad I n h a b i t e d quad ( a quad : quad T y p e ) quad : quad T y p e quad w h e r e) ) ( quad mono(d e f a u l t quad : quad a) )$

类的定义语法与结构体相同，只是使用关键字 #[#strong[class]] 代替了 #[#strong[structure]]。参数 α 代表可以作为该类成员的任意类型。这个特定的类型类拥有单个参数和单个字段，但通常情况下，一个类型类可以拥有多个参数和多个字段。

任何拥有至少一个元素的类型都可以被注册为 #[#strong[Inhabited]] 类型类的实例。例如，我们可以通过选择一个任意数字作为默认值来注册 ℕ:

```txt
instance Nat.Inhabited : Inhabited ℕ :=
  { default := 0 }
```

这指定了一个名字为 #[#strong[Nat.Inhabited]]、类型为 #[#strong[Inhabited ℕ]] 的值。因为我们Canonical Instance使用的是关键字 #[#strong[instance]] 而非 #[#strong[def]]，因此该结构体值被注册为「#[#strong[典范实例]]」，以便在需要类型为 #[#strong[Inhabited ℕ]] 的结构体时使用。在存储类型类实例的全局表中，现在有一个条目:


$ mono(I n h a b i t e d N |-> N a t . I n h a b i t e d) $


对于列表，即使 α 不包含任何居留元，空列表也是一个显而易见的默认值:

$( mono(i n s t a n c e ~ L i s t "_" I n h a b i t e d ~ ( a ~ : ~ mono(T y p e) ) ~ : ~ I n h a b i t e d ~ ( L i s t ~ a )) ) ( quad : = ) ( quad \{ ( mono(d e f a u l t ~ : = ~ [ ]) ) \} )$

这在全局表中添加了以下条目:


$ mono(I n h a b i t e d) ( mono(L i s t) mono(? G) ) |-> mono(L i s t) . mono(I n h a b i t e d) $


作为一个例子，观察到类型为 #[#strong[α → β]] 的有限函数可以用它们的函数表来表示，函数表的类型为 #[#strong[β × ⋯ × β]]（包含 #[#strong[|α|]] 个 β 的副本）。因此， $| alpha -> beta | = | beta | ^ ( | alpha | )$ 。要使结果为 0，必须满足 #[#strong[|β| = 0]] 且 $| a | != theta _ ( 0 )$ 。换句话说，如果 \(1\) β 有居留元或 \(2\) α「没有」居留元，则类型 #[#strong[α → β]] 有居留元。我们关注情况 \(1\):

```txt
instance Fun.Inhabited {α β : Type} [Inhabited β] :
  Inhabited (α → β) :=
  { default := fun a : α ↦ Inhabited.default }
```

2尽管名称如此，但相比 Haskell 的类型类而言，Lean 的类型类机制与 Scala 的mp c argumen 隐式参数的关系的关系更密切。

该实例本身依赖于类型类相同但类型不同的实例, 这种情况经常发生。Pair Product Type

#[#strong[偶对]]的类型 #[#strong[α × β]]，也称为#[#strong[积类型]]，包含形式为 #[#strong[\(a, b\)]] 的值，其中 #[#strong[a : α]] 且 #[#strong[b :]] β。给定一个偶对 #[#strong[ab : α × β]]，可以通过编写 #[#strong[Prod.fst ab]] 和 #[#strong[Prod.snd ab]] 来提取其第一和第二分量。要提供 #[#strong[α × β]] 的居留元，我们需要 α 的居留元和 β 的居留元:

```txt
instance Prod.Inhabited {α β : Type}
    [Inhabited α] [Inhabited β] :
  Inhabited (α × β) :=
  { default := (Inhabited.default, Inhabited.default) }
```

使用 #[#strong[Inhabited]] 类型类，我们可以定义列表上的「head」操作:即返回列表第一个元素的函数。由于空列表不包含任何元素，因此在这种情况下没有可以返回的有意义的值。给定一个属于 #[#strong[Inhabited]] 类型类的类型，我们可以简单地返回其默认值:

```txt
def head {α : Type} [Inhabited α] : List α → α
  | [] => Inhabited.default
  | x :: _ => x
```

通过编写 #[#strong[\[Inhabited α\]]]，我们要求 α 属于 #[#strong[Inhabited]]。这允许我们在定义中访问 #[#strong[Inhabited.default]]。

语法 #[#strong[\[Inhabited α\]]] 为 #[#strong[head]] 常量添加了一个隐式参数。但与其他隐式参数不同，Lean 会通过所有已声明的实例进行「类型类搜索」，以确定该参数的值。因此，在运行命令

```txt
#eval head ([] : List ℕ)
```

时，Lean 会寻找 #[#strong[Inhabited ℕ]] 的实例并找到我们上面声明的实例 #[#strong[Nat.Inhabited]]。在那次声明中，我们将 #[#strong[default]] 设置为 0，因此这就是 #[#strong[\#eval]] 打印出的内容。如果有多个实例适用且 Lean 选择了错误的一个，我们可以使用 \@ 语法将类型类参数转换为显式参数，并提供所需的类型类实例。

让我们仔细看看 #[#strong[Inhabited.default]]:

```txt
Inhabited.default {α : Type} [Inhabited α] : α
```

注意方括号 #[#strong[\[ \]]] 的使用。当我们使用 #[#strong[Inhabited.default α]] 来定义 #[#strong[head]] 时，Lean 会在注册实例的全局表和局部语境中寻找 #[#strong[Inhabited α]] 的实例。全局表包含#[#strong[Inhabited ℕ]] 的条目，但没有匹配 #[#strong[Inhabited α]] 的条目。另一方面，局部语境中包含一个类型为 #[#strong[Inhabited α]] 的匿名参数，它会被使用。

Lean 的核心库对 #[#strong[List.head]] 的定义与我们完全相同。在实践中，几乎所有的类型都是非空的（明显的例外是 #[#strong[False]]），所以 #[#strong[Inhabited]] 限制几乎不是问题。

我们可以证明关于 #[#strong[Inhabited]] 类型类的抽象定理，例如:

= 5.6. 类型类 <2>

```txt
theorem head_head {α : Type} [Inhabited α] (xs : List α)
    :
    head [head xs] = head xs
```

为了在类型为 #[#strong[List α]] 的列表上使用运算符 #[#strong[head]]，需要假设 #[#strong[\[Inhabited α\]]]。如果我们省略这个假设，Lean 会抛出一个错误，告诉我们「类型类合成失败」。

还有更多只有常量但没有性质的类型类，包括:

```txt
class Zero (α : Type)        class One (α : Type)
   where                        where
  zero : α                     one : α

class Neg (α : Type)         class Inv (α : Type)
   where                        where
  neg : α → α                  inv : α → α

class Add (α : Type)         class Mul (α : Type)
   where                        where
  add : α → α → α              mul : α → α → α
```

这些#[#strong[语法类型类]]引入了在不同语境下拥有不同语义的常量。例如，#[#strong[one]] 可以代表自然数 1、整数 1、实数 1、单位矩阵以及许多其他「一」的概念。这些类型类的Monoid主要目的是为丰富的代数类型类层次结构（群、#[#strong[幺半群]]、环、域等）奠定基础，并允Overloading许#[#strong[重载]]常见的数学符号，如 +、\*、0、1 和 #[#strong[⁻¹]]。

语法类型类不会对可以声明为实例的类型强加严格的限制。相比之下，#[#strong[语义类型类]]包含的性质则用于约束给定常量的行为。

在第 3.6 节中，我们遇到了以下语义类型类:

```txt
class Std.Commutative (α : Type) (f : α → α → α) where
  comm : ∀a b, f a b = f b a
```

```txt
class Std.Associative (α : Type) (f : α → α → α) where
  assoc : ∀a b c, f (f a b) c = f a (f b c)
```

这一次，关联不再是从类型到常量，而是从类型「以及一个函数」到性质。Lean并不介意这种称谓上的偏差:尽管它们被称为类型类，但 Lean 的类型类非常灵活，可以用来表示各种约束。

从概念上讲，#[#strong[Std.Commutative]] 是一个三元组 #[#strong[\(α, f, comm\)]] 的依值类型，#[#strong[Std.Associative]] 也是如此。f 的类型取决于 α，而 #[#strong[comm]] 的类型取决于 α 和 f。尽管它们是参数，但 α 和 f 也与 #[#strong[comm]] 一起存储。

在第 3.6 节中，我们将 ℕ 上的 #[#strong[add]] 函数注册为一个可交换且可结合的操作:

```txt
instance Associative_add : Std.Associative add :=
  { assoc := add_assoc }
```

```txt
instance Commutative_add : Std.Commutative add :=
  { comm := add_comm }
```

每当我们尝试访问 #[#strong[ ℕ add]] 时，都会得到 #[#strong[add\_comm]]，对于 #[#strong[ ℕ add]] 也是如此。策略 #[#strong[ac\_rfl]] 会尝试查找问题中所有二元运算符的 #[#strong[comm]] 和 #[#strong[assoc]] 性质，并在性质存在时利用它们。

定义类型类的通用语法如下:

```txt
class 类名(参数 1 : 类型 1) . . . (参数 k : 类型 k)
  [extends 结构体₁， ...，结构体m] where
  常量名 1 : 常量类型 1

  常量名 n : 常量类型 n
  性质名 1 :  1

  性质名 p :  p
```

实例化类型类的通用语法如下:

```autohotkey
instance 实例名 : 类型类 参数 :=
 { 常量 1 := 定义 1,

  n :=  n,
  1 :=  1,

  p :=  p }
```

= 5.7 列表 <section>

Lean 提供了丰富的有限列表函数库。在本节中，我们将回顾其中的一些，并定义一些我们自己的函数；这些练习有助于我们熟悉 Lean 中的函数式编程。

在第一个例子中，我们对一个列表进行分类讨论:

```txt
theorem head_head_cases {α : Type} [Inhabited α]
      (xs : List α) :
    head [head xs] = head xs :=
```

= 5.7. 列表 <1>

```ruby
by
  cases xs with
  | nil       => rfl
  | cons x xs' => rfl
```

该证明依赖于 #[#strong[cases]]，它是 #[#strong[induction]] 的近亲。它对其参数进行分类讨论，但不生成归纳假设。调用 #[#strong[cases xs]] 将目标 #[#strong[⊢ P\[xs\]]] 转换为两个子目标:#[#strong[⊢ P\[\[\]\]]] 和#[#strong[⊢ P\[x :: xs'\]]]。我们其实也可以使用 #[#strong[induction xs]]。如果你在 #[#strong[induction]] 和#[#strong[cases]] 之间犹豫不决，那么总是可以选择 #[#strong[induction]]，然后看看你是否需要归纳假设⸺如果你不需要它，那么将 #[#strong[induction]] 替换为 #[#strong[cases]] 来明确表示不需要是一种良好的风格。

在结构化证明中，我们可以使用 #[#strong[match]] 表达式来执行分类讨论:

```txt
theorem head_head_match {α : Type} [Inhabited α]
      (xs : List α) :
    head [head xs] = head xs :=
  match xs with
  | List.nil        => by rfl
  | List.cons x xs' => by rfl
```

在下一个例子中，我们展示了如何利用构造子的#[#strong[单射性]]。当等式两边都应用了相同的构造子时，#[#strong[cases]] 策略会利用单射性来化简等式。在下面的证明中，化简前的等式是 #[#strong[x :: xs = y :: ys]]:

```txt
theorem injection_example {α : Type} (x y : α) (xs ys :
   List α)
      (h : x :: xs = y :: ys) :
    x = y ∧ xs = ys :=
  by
    cases h
    simp
```

#[#strong[cases]] 策略在整个目标中将 y 替换为 x，将 #[#strong[ys]] 替换为 #[#strong[xs]]，产生子目标

```txt
⊢ x = x ∧ xs = xs
```

这可以由 #[#strong[simp]] 轻松证明。

当构造子不同时，#[#strong[cases]] 策略也可用于识别不可能的情况:

```txt
theorem distinctness_example {α : Type} (y : α) (ys :
   List α)
      (h : [] = y :: ys) :
```

```txt
theorem map_comp {α β γ : Type} (f : α → β) (g : β → γ)
```

```txt
  False :=
by cases h
```

接下来，我们定义列表上的#[#strong[映射函数]]:这种函数将其参数 f（其本身也是一个函数）应用到集合中存储的所有元素上。

```rust
def map {α β : Type} (f : α → β) : List α → List β
  | [] => []
  | x :: xs => f x :: map f xs
```

请注意，由于 f 在递归调用中不会改变，因此我们将其作为一个整体定义的参数。另一种选择（也是在递归调用中会改变的参数的唯一选择）如下:

```txt
def mapArgs {α β : Type} : (α → β) → List α → List β
  | _, [] => []
  | f, x :: xs => f x :: mapArgs f xs
```

映射函数的一个基本性质是，如果其参数是恒等函数（#[#strong[fun x ↦ x]]），则它们没有效果:

```txt
theorem map_ident {α : Type} (xs : List α) :
    map (fun x ↦ x) xs = xs :=
  by
    induction xs with
    | nil          => rfl
    | cons x xs' ih => simp [map, ih]
```

另一个基本性质是，连续的映射可以压缩为单个映射，其参数是所涉及函数的复合:

```txt
    (xs : List α) :
  map g (map f xs) = map (fun x ↦ g (f x)) xs :=
by
  induction xs with
  | nil           => rfl
  | cons x xs' ih => simp [map, ih]
```

在引入新操作时，将这些操作与其他操作组合使用时的行为展示出来是非常有用的。示例如下:

```txt
theorem map_append {α β : Type} (f : α → β)
      (xs ys : List α) :
```

= 5.7. 列表 <2>

```txt
  map f (xs ++ ys) = map f xs ++ map f ys :=
by
  induction xs with
  | nil           => rfl
  | cons x xs' ih => simp [map, ih]
```

值得注意的是，最后三个证明在文本上是完全相同的。这些是典型的 #[#strong[induction]] –#[#strong[rfl]]–#[#strong[simp]] 证明。

下一个列表操作删除列表的第一个元素，返回其尾部:

```txt
def tail {α : Type} : List α → List α
  | []    => []
  | _ :: xs => xs
```

对于 #[#strong[\[\]]]，我们简单地返回 #[#strong[\[\]]] 作为其自身的尾部。

与 #[#strong[tail]] 对应的是提取列表第一个元素的函数。我们已经在第 5.6 节中回顾了一种使用 #[#strong[Inhabited]] 类型类的方案。另一种可行的定义是使用 #[#strong[Option]] 包装:

```txt
def headOpt {α : Type} : List α → Option α
  | []    => Option.none
  | x :: _ => Option.some x
```

类型 #[#strong[Option α]] 有两个构造子:#[#strong[Option.none]] 和 #[#strong[Option.some a]]，其中 #[#strong[a : α]]。当没有有意义的值可以返回时，我们使用 #[#strong[Option.none]]，否则使用 #[#strong[Option.some]]。我们可以将 #[#strong[Option.none]] 视为函数式编程中的空指针，但与空指针（和空引用）不同，类型系统会防止不安全的解引用。要检索存储在 #[#strong[Option]] 中的值，我们必须进行模式匹配。示意图如下:

```txt
match headOpt xs with
  | Option.none => handleTheError
  | Option.some x => doSomethingWithValue x
```

我们不能简单地写 #[#strong[doSomethingWithValue \(headOpt xs\)]]，因为这会产生类型错误。类型系统强迫我们考虑错误处理。

利用依值类型的力量，我们有另一种实现偏函数的方法⸺ 即，我们可以指定一个前置条件。调用者必须随后传递一个前置条件得到满足的证明作为参数:

```txt
def headPre {α : Type} : (xs : List α) → xs ≠ [] → α
  | [], hxs => by simp at *
  | x :: _, hxs => x
```

#[#strong[headPre]] 函数接受两个显式参数。第一个参数 #[#strong[xs]] 是一个列表。第二个参数 #[#strong[hxs]]是 #[#strong[xs ≠ \[\]]] 的证明。由于第二个参数的类型 #[#strong[xs ≠ \[\]]] 取决于第一个参数，我们必须使用依值类型语法 #[#strong[\(xs : List α\) →]] 而不是 #[#strong[List α →]]，以便我们可以命名第一个参数。函数的结果是类型为 α 的值；由于有了前置条件，不需要 #[#strong[Option]] 包装。

第二个参数用于排除 #[#strong[xs]] 为 #[#strong[\[\]]] 的情况。在这种情况下，该参数（称为 #[#strong[hxs]]）是Contradiction #[#strong[\[\] ≠ \[\]]] 的证明，而这是不可能的。证明由此导出一个#[#strong[矛盾]]，并利用它导出一个任意的 $alpha _ ( 0 )$ 从矛盾中，我们可以导出任何东西，甚至是 α 的一个居留元。

然后我们可以如下调用该函数:

```asm
#eval headPre [3, 1, 4] (by simp)
```

这会打印出 3。第二个参数 #[#strong[by simp]] 是 #[#strong[\[3, 1, 4\]]] 不为 #[#strong[\[\]]] 的证明。

现在，给定两个长度相同的列表 $[ x _ ( 1 ) , dots.h , x _ ( n ) ]$ 和 $[ y _ ( 1 ) , dots.h , y _ ( n ) ] , sans(r) _ ( sans(Z i p) sans(L) )$ 操作构造一个由偶对组成的列表 $[ ( x _ ( 1 ) , y _ ( 1 ) ) , . . . , ( x _ ( n ) , y _ ( n ) ) ]$

```txt
def zip {α β : Type} : List α → List β → List (α × β)
  | x :: xs, y :: ys => (x, y) :: zip xs ys
  | [],     _      => []
 | _ :: _, []     => []
```

如果一个列表比另一个短，该函数也是有定义的。例如， $sans(z i p) [ sans(a) , sans(b) , sans(c) ] [ sans(x) , sans(y)$ $[ ( upright(a), x ), ( upright(b), y ) ]$ 。请注意，这种拥有三个情况的递归偏离了结构化递归架构。

列表的长度是通过递归定义的:

```txt
def length {α : Type} : List α → ℕ
  | []    => 0
  | x :: xs => length xs + 1
```

我们可以关于 #[#strong[zip]] 结果的长度说一些有趣的事情⸺即，它是两个输入列表长度中的较小值:

```txt
theorem length_zip {α β : Type} (xs : List α) (ys : List
    β) :
    length (zip xs ys) = min (length xs) (length ys) :=
  by
    induction xs generalizing ys with
    | nil           => simp [zip, min, length]
    | cons x xs' ih =>
      cases ys with
      | nil        => rfl
      | cons y ys' => simp [zip, length, ih ys',
   min_add_add]
```

上面的证明教会了我们又一个技巧。归纳假设是

```txt
ih : ∀ys : list β, length (zip xs ys) = min (length xs) (length ys)
```

= 5.7. 列表 <3>

Generalized为什么这里有一个 ∀ 量词？#[#strong[induction xs generalizing ys]] 策略#[#strong[泛化]]了定理陈述，使得归纳假设不再局限于证明目标中的某个固定 #[#strong[ys]]，而是可以用于 #[#strong[ys]] 的任意值。这里需要这种灵活性，因为我们想用 #[#strong[ys]] 的尾部（称为 #[#strong[ys']]）而不是 #[#strong[ys]] 本身来实例化该量词。

证明依赖于一个关于 #[#strong[min]] 函数的定理，我们需要自己证明它:

```txt
theorem min_add_add (l m n : ℕ) :
    min (m + l) (n + l) = min m n + l :=
  by
    cases Classical.em (m ≤ n) with
    | inl h => simp [min, h]
    | inr h => simp [min, h]
```

回想定义 #[#strong[min a b = \(if a ≤ b then a else b\)]]。要对 #[#strong[min]] 进行推理，我们经常需要对条件 #[#strong[a ≤ b]] 进行分类讨论。这可以通过使用 #[#strong[cases Classical.em \(a ≤ b\)]]来实现。这会创建两个子目标:一个以 #[#strong[a ≤ b]] 为假设，另一个以 #[#strong[¬ a ≤ b]] 为假设。假设在每种情况下都可以作为 h 使用。

在结构化证明中，有两种方法可以对命题进行分类讨论:

```txt
theorem min_add_add_match (l m n : ℕ) :
    min (m + l) (n + l) = min m n + l :=
  match Classical.em (m ≤ n) with
  | Or.inl h => by simp [min, h]
  | Or.inr h => by simp [min, h]
```

```txt
theorem min_add_add_if (l m n : ℕ) :
    min (m + l) (n + l) = min m n + l :=
  if h : m ≤ n then
    by simp [min, h]
  else
    by simp [min, h]
```

我们再次看到，用于编写函数式程序的机制（如 #[#strong[match]] 和 #[#strong[if]]–#[#strong[then]]–#[#strong[else]]）也可用于编写结构化证明（毕竟证明也是项）。我们现在可以为第 4.7 节末尾呈现的表格添加几行:

#table(
  columns: 3,
  [策略式证明], [结构化证明], [原始证明项], [cases t], [match t with], [match t with], [cases Classical.em Q:], [if Q then ... else], [if Q then ... else]
)

我们以一个关于 #[#strong[map]] 和 #[#strong[zip]] 的分配律结束:

```txt
theorem map_zip {α α' β β' : Type} (f : α → α') (g : β
   → β') :
    ∀xs ys, map (fun (a, b) ↦ (f a, g b)) (zip xs ys) =
    zip (map f xs) (map g ys)
  | x :: xs, y :: ys => by simp [zip, map, map_zip f g
   xs ys]
  | [],              => by rfl
             _
  | _ :: _, []       => by rfl
```

左侧的模式与 #[#strong[zip]] 定义中使用的模式完全对应。这比分别对 #[#strong[xs]] 进行归纳和对#[#strong[ys]] 进行分类讨论要简单得多，就像我们在证明 #[#strong[length\_zip]] 时所做的那样。好的证明通常遵循它们所基于的定义的结构。

在 #[#strong[zip]] 的定义和 #[#strong[map\_zip]] 的证明中，我们小心地指定了三个不重叠的模式。也可以编写拥有重叠模式的等式，例如:

```ruby
def f {α : Type} : List α → ⋯
  | [] => …
  | xs => … xs …
```

由于模式是按顺序应用的，上述命令定义的函数与以下函数相同:

```txt
def f {α : Type} : List α → ⋯
  | []     => …
  | x :: xs => … (x :: xs) …
```

我们通常建议使用后者，即更显式的风格，因为这样产生的意外更少。

= 5.8 二叉树 <section>

树状对象通过带构造子的归纳类型来定义，其构造子接受多个递归参数。#[#strong[二叉树]]的节点最多有两个子节点。Lean 对二叉树的定义如下:

```ocaml
inductive Tree (α : Type) : Type
  | nil : Tree α
  | node : α → Tree α → Tree α → Tree α
```

对于二叉树，结构归纳会产生两个归纳假设，内部节点的每个子树各一个。为了通过对 t 进行结构归纳来证明目标 #[#strong[t : Tree α ⊢ P\[t\]]]，我们需要展示以下子目标:

```txt
                                          ⊢ P[Tree.nil]
a : α, l r : Tree α, ih_l : P[l], ih_r : P[r] ⊢ P[Tree.node a l r]
```

Mirror Operation对树而言，对应列表翻转操作的是#[#strong[镜像操作]]:

= 5.8. 二叉树 <1>

```txt
def mirror {α : Type} : Tree α → Tree α
  | Tree.nil        => Tree.nil
  | Tree.node a l r => Tree.node a (mirror r) (mirror l)
```

镜像可以直接定义，无需借助于某些#[#strong[追加]]操作。因此，关于 #[#strong[mirror]] 的推理比关于 #[#strong[reverse]] 的推理更简单，如下所示:

```txt
 theorem mirror_mirror {α : Type} (t : Tree α) :
     mirror (mirror t) = t :=
  by
     induction t with
     | nil                  => rfl
     | node a l r ih_l ih_r => simp [mirror, ih_l, ih_r]
       Informal
更详细的非形式证明如下：
```

```txt
证明采用对 t 的结构归纳法。
情况 Tree.nil：我们必须证明 mirror (mirror Tree.nil) = Tree.nil。
这直接遵循 mirror 的定义。
```

```txt
 (ih_l) mirror (mirror l) = l (ih_r) mirror (mirror r) = r
我们必须证明 mirror (mirror (Tree.node a l r)) = Tree.node
a l r。我们有
```

```txt
  mirror (mirror (Tree.node a l r))
= mirror (Tree.node a (mirror r) (mirror l)) （通过 mirror
的定义）
= Tree.node a (mirror (mirror l)) (mirror (mirror r))（同
上）
= Tree.node a l (mirror (mirror r))         （通过 ih_l）
= Tree.node a l r                           （通过 ih_r）
                                                    □
```

为了在 Lean 证明中达到同样的详细程度，我们可以使用计算块（第 4.4 节）而非#[#strong[simp]]:

```ocaml
theorem mirror_mirror_calc {α : Type} :
    ∀t : Tree α, mirror (mirror t) = t
  | Tree.nil        => by rfl
  | Tree.node a l r =>
```

```txt
calc
  mirror (mirror (Tree.node a l r))
  = mirror (Tree.node a (mirror r) (mirror l)) :=
    by rfl
   = Tree.node a (mirror (mirror l))
    (mirror (mirror r)) :=
    by rfl
    = Tree.node a l (mirror (mirror r)) :=
    by rw [mirror_mirror_calc l]
    = Tree.node a l r :=
    by rw [mirror_mirror_calc r]
```

我们以以下定理结束本节，该定理在第 6 章中会很有用:

```txt
theorem mirror_Eq_nil_Iff {α : Type} :
    ∀t : Tree α, mirror t = Tree.nil ↔ t = Tree.nil
  | Tree.nil        => by simp [mirror]
  | Tree.node _ _ _ => by simp [mirror]
```

= 5.9 Cases 策略 <cases>

#[#strong[cases]]

```txt
cases 项 -with
| 构造子 1 名称列表 1 => 策略 1

| 构造子n 名称列表n => 策略n]
```

#[#strong[cases]] 策略对指定的项进行分类讨论。这会产生与该项类型定义中的构造子数量相同的子目标。该策略与 #[#strong[induction]] 类似，不同之处在于它不产生归纳假设，并且会自动排除不可能的情况。可选名称名称列表 1, …, 名称列表 n 用于任何出现的变量或假设。

```txt
cases 形如-l-等于-r-的假设
```

#[#strong[cases]] 策略也可以用于形如 #[#strong[l = r]] 的假设 h。它将 r 与 l 进行匹配，并在目标的各处将所有出现的 r 中的变量替换为 l 中相应的项。如果需要，可以使用 #[#strong[clear h]]删除剩余的假设 #[#strong[l = l]]。

```txt
cases Classical.em (命题 ) with
| inl 为真时的名称 => 为真时的策略
| inr 为假时的名称 => 为假时的策略
```

#[#strong[cases]] 策略还可以用于对命题进行分类讨论。会出现两种情况:一种是命题为真，另一种是命题为假。可选名称为真时的名称和为假时的名称分别用于真和假情况下的假设。

= 5.10 依值归纳类型 <section>

归纳类型 #[#strong[List α]] 和 #[#strong[Tree α]] 属于 Lean 的简单类型部分。归纳类型也可以依赖Vector于（非类型的）项。一个典型的例子是长度为 n 的列表，或者称为#[#strong[向量]]:

```txt
inductive Vec (α : Type) : ℕ → Type where
  | nil                                : Vec α 0
  | cons (a : α) {n : ℕ} (v : Vec α n) : Vec α (n + 1)
```

因此，项 #[#strong[Vec.cons 3 \(Vec.cons 1 Vec.nil\)]] 的类型为 #[#strong[Vec ℕ 2]]。通过在类型中编码向量长度，我们可以提供有关函数结果的更精确信息。例如 #[#strong[Vec.reverse]]函数反转向量，它会将值 #[#strong[Vec α n]] 映射到拥有相同 n 的相同类型的另一个值。而#[#strong[Vec.zip]] 可以要求其两个参数拥有相同的长度。固定长度的向量和矩阵在计算机科学和数学中都很有用。

不幸的是，这种更精确的信息是有代价的。当依值归纳类型所依赖的项是可证明相等但不是在计算上语法相等（例如 #[#strong[m + n]] 与 #[#strong[n + m]]）时，它们会引起困难。在本指南中，我们通常会避免使用依值归纳类型。本节简要介绍它们是为了完整性。明确地说:这不属于考试内容。

下面的定义引入了列表和向量之间的转换:

```txt
def listOfVec {α : Type} : ∀{n : ℕ}, Vec α n → List α
  | _, Vec.nil     => []
  | _, Vec.cons a v => a :: listOfVec v

def vecOfList {α : Type} :
    ∀xs : List α, Vec α (List.length xs)
  | []     => Vec.nil
  | x :: xs => Vec.cons x (vecOfList xs)
```

#[#strong[listOfVec]] 转换接受类型 α、长度 n 以及 α 上长度为 n 的向量作为参数，并返回 α 上的列表。虽然我们不关心长度 n，但它仍然需要作为一个参数，因为它出现在第三个参数的类型中。我们将前两个参数 α 和 n 设置为隐式的，因为它们可以从第三个参数的类型中推断出来。

#[#strong[vecOfList]] 转换接受类型 α 和 α 上的列表作为参数，并返回与列表长度相等的向量。Lean 的类型检查器足够强大，可以确定两个右侧拥有所需的类型。

根据 PAT 原理，证明类似于函数定义。让我们验证将向量转换为列表是否保持其长度:

```ocaml
theorem length_listOfVec {α : Type} :
    ∀(n : ℕ) (v : Vec α n), List.length (listOfVec v) =
   n
  | _, Vec.nil      => by rfl
  | _, Vec.cons a v =>
    by simp [listOfVec, length_listOfVec _ v]
```

为了通过对 v 进行结构归纳来证明目标 #[#strong[v : Vec α n ⊢ P\[v\]]]，我们可能会天真地认为展示以下两个子目标就足够了:

$( tack.r sans(P) [ sans(V e c "_" n i l) ] ) ( sans(m : N "," a : a "," u : V e c "_" a m "," i h : P [ u ]) tack.r sans(P) [ sans(V e c "_" c o n s "_" a u) ] )$

这是天真的，因为子目标甚至不是类型正确的:#[#strong[P\[ \]]] 中的洞拥有类型 #[#strong[Vec α n]] Inhabitant（其原始#[#strong[居留元 v]] 的类型），所以我们不能简单地将类型为 #[#strong[Vec α 0]]、#[#strong[Vec α m]] 和 #[#strong[Vec α \(m + 1\)]] 的 #[#strong[Vec.nil]]、u 或 #[#strong[Vec.cons a u]] 填入那个洞中。我们必须每次都调整P，将 n 替换为 0、m 或 #[#strong[m + 1]]。使用符号 $sans(P) _ ( upright(t) ) [ upright(~ I ~) ]$ 表示 #[#strong[P\[ \]]] 的变体，其中所有出现的n 都被项 t 替换，我们得到:

$( tack.r sans(P _ ( 0 )) [ sans(V e c "_" n i l) ] ) ( sans(m : N "," a : a "," u : V e c "_" a m "," i h : P _ ( m ) [ u ]) tack.r sans(P _ ( m + 1 )) [ sans(V e c "_" c o n s "_" a u) ] )$

使用 #[#strong[cases]] 策略的分类讨论证明与之类似，但不含归纳假设。通常，长度 n 不会是一个变量，而是一个复杂的项。那么将 #[#strong[P\[ \]]] 中的 n 替换可能并不拥有直观意义。使用 #[#strong[cases]]，相应的子目标会被默默地消除。因此，对类型为 #[#strong[Vec α 0]] 的值进行分类讨论将只产生一个子目标，形式为 #[#strong[⊢ P\[Vec.nil\]]]，因为 0 永远不可能等于形式为 #[#strong[m + 1]] 的项。

依值类型的模式匹配是微妙的，因为我们要匹配的值的类型可能会根据构造子的不同而改变。给定 #[#strong[v : Vec α n]]，我们可能会尝试编写:

$( ( ( sans(m a t c h ~ v ~ w i t h) ) ) ( ( sans(l ~ V e c . n i l) ) ) ( ( sans(l ~ V e c . c o n s ~ a ~ u ~) ) = > dots.h ) )$

但这与我们上面第一次尝试归纳证明时一样天真。由于类型 #[#strong[Vec α n]] 中的项 n可能会根据构造子的不同而改变，我们必须对 n 也进行模式匹配:

$& ( sans(m a t c h quad n "," quad v quad w i t h) ) & ( quad | quad circle.tiny , quad sans(V e c quad n i l l) quad = > quad dots ) & ( quad | quad sans(m + 1 "," quad V e c quad c o n s quad a quad u quad = > quad dots) )$

从本质上讲，这等同于

```txt
match n, v with
| 0,    @Vec.nil α        => …
| m + 1, @Vec.cons α a m u => …
```

通常，在第一列放置占位符就足够了:

```txt
match n, v with
| _, Vec.nil     => …
| _, Vec.cons a u => …
```

对 n 进行模式匹配却忽略其结果可能看起来有些自相矛盾，但如果没有它，Lean就无法推断 #[#strong[Vec.cons]] 的第二个隐式参数。在这方面，#[#strong[cases]] 比 #[#strong[match]] 更用户友好。

= 5.11 新引入的 Lean 结构总结 <lean>

#[#strong[声明]]

```txt
class        将结构体类型声明为类型类
instance     将结构体值声明为类型类的实例
structure    引入结构体类型及其选择器
```

#[#strong[表达式]]

Decidable #[#strong[if]] . . . #[#strong[then]] . . . #[#strong[else]] 对#[#strong[可判定]]命题进行分类讨论#[#strong[match]] . . . #[#strong[with]] 进行模式匹配

#[#strong[策略]]

#[#strong[cases]] 执行分类讨论
