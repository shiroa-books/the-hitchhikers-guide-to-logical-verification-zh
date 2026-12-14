#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "1. 类型与项", is-chapter: true)

Term Expression Type我们从学习 Lean 的基础知识开始，首先了解项（也称为#[#strong[表达式]]）及其类型。Calculus of Inductive Construction Dependent Types

Lean 的逻辑基础是一种丰富的逻辑，叫做#[#strong[归纳构造演算]]，它支持#[#strong[依值类型]]。Lean的逻辑灵感源自 λ-演算，类似于 Haskell、OCaml 和 Standard ML 等类型化函数式编程语言。即使您从未使用过这些语言，也能从现代语言（例如 C++、Java、Python）中找到许多类似的概念。大致来说:


$ upright(L e q n) = "函数式编程" + "逻辑" $


如果你有数学背景，那么你可能已经了解过函数式编程的大部分关键概念了，有时它们有不同的名称。例如，Haskell 程序:


$ & mono(f i b) Theta = Theta & mono(f i b) 1 = 1 & mono(f i b) sans(n) = mono(f i b) (sans(n) - 2) + mono(f i b) (sans(n) - 1) $


与数学定义非常吻合:


$ & h b a r h b a r b(n)= l e f t \{ & 0 & "若" n = 0, & 1 & "若" n = 1, & h b a r b(n - 2) + h b a r b(n - 1) & "若" n >= 2. & r i g h t . $


在本章中，我们将关注 Lean 语言中一个不包含依值类型的部分，称为#[#strong[简单类型论]]Higher-Order Logic（或#[#strong[高阶逻辑]]）。这大致相当于简单类型的 λ-演算 \[4\]，并添加了一个相等运算符（=）。它是一种抽象的、极简版的编程语言，其函数调用机制预示了函数式编程的出现。

= 1.1 类型 <section>

Type

#[#strong[类型]]可以是基本类型，例如 ℤ、ℚ 和 #[#strong[Bool]]，也可以是#[#strong[全函数σ → τ]]，其中 σ 和τ 本身就是类型。类型指明了表达式可以求出何种值，它们引入了一个在数学中隐式遵循的规则。原则上来说，没有什么可以阻止数学家陈述 #[#strong[1 ∈ 2]]，但类型规则会将其标记为可能有误。

从语义上讲，类型可以被视为集合。我们通常会定义类型 ℤ、ℚ 和 #[#strong[Bool]]，以便它们忠实地刻画数学家的 Z 和 Q，以及计算机科学家的布尔值，函数箭头 \(→\) 也是如此。然而，尽管它们有相似之处，Lean 和数学却是截然不同的语言。Lean 的类型Interpreted可以被#[#strong[解释]]为集合，但它们本身并非集合。

= Higher-Order Type <higher-order-type>

#[#strong[高阶类型]]是箭头 → 左侧包含嵌套的 → 的类型，例如类型 $( ZZ -> ZZ ) -> bb( 0 ) _ ( circle.tiny )$ 此类类型的值是接受其他函数作为参数的函数。因此，#[#strong[\(ℤ → ℤ\) → ℚ]] 是一个一元函数类型，它接受一个 #[#strong[ℤ → ℤ]] 类型的函数作为参数，并返回一个 ℚ 类型的值。

= 1.2 项 <section>

rm简单类型论的项，也称为表达式，包括以下几种:

#[#strong[常量 c]];

#[#strong[变量 x]];

Application

#[#strong[应用 t u]];

#[#strong[匿名函数 fun x ↦ t]]（也称为 λ-表达式）。

上面的 t 和 u 表示任意项。我们也可以写作 #[#strong[t : σ]] 来表示 t 具有类型 σ。

每一种项的具体解释如下:

常量 #[#strong[c : σ]] 是一个类型为 σ 的符号，它的含义在当前的全局#[#strong[语境]]下是固定的。例如，一个算术理论可能包含常量 #[#strong[0 : ℤ]]、#[#strong[1 : ℤ]]、#[#strong[abs : ℤ → ℕ]]、#[#strong[square : ℕ → ℕ]]和 #[#strong[prime : ℕ → Bool]]。常量包括函数（例如 #[#strong[abs]]）和谓词（例如 #[#strong[prime]]）。

变量 #[#strong[x : σ]] 要么是#[#strong[绑定]]的，要么是#[#strong[自由]]的。一个绑定的变量会引用一个匿名函Context数 #[#strong[fun x : σ ↦ t]] 中的输入 x。反之，一个自由变量是在局部#[#strong[语境]]下声明的，这一概念将在后面解释。

应用 #[#strong[t u]]，其中 #[#strong[t : σ → τ]] 和 #[#strong[u : σ]]，是一个类型为 τ 的项，它表示将函数 t应用于参数 u 的结果。例如，如果 t 是 #[#strong[abs]]，u 是 0，则应用是 #[#strong[abs 0]]。除非它是一个复杂的项，否则不需要在参数周围加上括号，例如 #[#strong[prime \(abs 0\)]]。

给定一个项 #[#strong[t : τ]]，一个匿名函数 #[#strong[fun x : σ ↦ t]] 表示一个类型为 #[#strong[σ → τ]] 的Total Function#[#strong[全函数]]，它将每个类型为 σ 的输入值 x 映射到函数体 t，其中 x 可能出现在t 中。因此，#[#strong[fun x : ℤ ↦ square \(abs x\)]] 表示一个函数，它将 0 映射到#[#strong[square \(abs 0\)]]，将 1 映射到 #[#strong[square \(abs 1\)]]，依此类推。变量 x 称为被Binder #[#strong[fun]] 所绑定。因此，#[#strong[fun]] 被称为#[#strong[绑定器]]。对于数学家来说，一个更熟悉的语法可能是 #[#strong[x ↦ square \(abs x\)]]，没有 #[#strong[fun]] 关键字。

= 1.2. 项 <1>

常量和变量在语法上看起来很相似，但它们被视为不同的。常量是全局声明的，而变量则通过 #[#strong[fun]] 或其他绑定器在局部引入。

应用和匿名函数互为镜像:匿名函数「构造」一个函数；应用则「解构」一个函数。如果我们将两者结合起来会发生什么？如果我们将一个类型为 σ 的参数 u 应用到匿名函数 $( sans(f u n x) ) : ( sans(o) ) |-> ( sans(t) ) [ ( sans(x) ) ]$ ，其中 #[#strong[t\[x\]]] 表示某个可能包含 x 的项，那么我们就会得到项 #[#strong[t\[u\]]]。（这是一个稍微简化的视角。实际上，如果 $t [ x ]$ 包含一些绑定器，则可能需要重命名绑定变量以避免捕获 u 的自由变量。在 Lean 中，这种重命名会自动进行。）以下是一些应用匿名函数的示例:


$ (sans(f u n n : N |-> n)) sans(4) & quad "产生" quad sans(4) (sans(f u n n : N |-> s q u a r e (s q u a r e ) 5) & quad "产生" quad sans(s q u a r e (s q u a r e )) (sans(f u n y : Z |-> 1 0) & quad "产生" quad sans(1) (sans(f u n x : Z |-> (f u n y : Z |-> x))) sans(1) & quad "产生" quad sans(f u n y : Z |-> 1))) $


虽然我们的函数是一元函数（即它们只接受一个参数），但我们可以通过嵌套 #[#strong[fun]] Currying来构建 n 元函数，这需要使用一种名为#[#strong[柯里化]]的巧妙技巧。例如， $sans(f u n x : o) |->$ $( op(" f u n ") y : tau |-> x )$ 表示类型为 $sigma -> ( tau -> sigma )$ 的函数，它接受两个参数并返回第一个参数。严格来说， $sigma -> ( tau -> sigma )$ 接受一个参数并返回一个函数，而该函数又接受一个参数。

应用的方式与之类似:若 $sans(K) : = ( sans(f u n) sans(x) : sans(Z) |-> ( sans(f u n) sans(y) : sans(Z) |-> sans(x) ) )$ ，则 $sans(K) 1 = ()$ $( sans(f u n y) ) : ZZ |-> 1$ 且 $( bb(K) 1 ) Theta = 1$ 函数 K 在 #[#strong[K 1]] 中，如果只应用于一个参数，则被Partially Applied称为#[#strong[部分应用]]，因为它可以接受一个额外的参数。

柯里化是一个非常有用的概念，我们可以省略大多数的括号:


$ frak(o) -> frak(r) -> frak(o) quad & "表示" quad frak(o) -> (frak(r) -> frak(o)) sans(t u v) quad & "表示" quad (sans(t u)) sans(v) sans(f u n x : o |-> f u n y : frak(r) |-> t) quad & "表示" quad sans(f u n x : o |-> (f u n y : frak(r) |-> t )) $


我们还将使用以下缩写:


$ sans(f u n) ( sans(x) : sigma ) ( sans(y) : tau ) & |-> sans(t) quad "表示" quad sans(f u n) sans(x) : sigma |-> sans(f u n) sans(y) : tau |-> sans(t) sans(f u n) sans(x) sans(y) : sigma & |-> sans(t) quad "表示" quad sans(f u n) ( sans(x) : sigma ) ( sans(y) : sigma ) |-> sans(t) $


此外，在匿名函数 $sans(f u n) times : sans(o) |-> sans(t)$ 中，我们通常可以省略类型注解 #[#strong[: σ]]:


$ & sans(f)sans(u)sans(n) sans(x) |-> sans(t) quad "表示" quad sans(f)sans(u)sans(n) sans(x) : sans(o) |-> sans(t) $


然后，Lean 会尝试根据函数体 t 和匿名函数周围的语境推断其类型。类型推断可以简化符号，并节省一些按键。

在数学中，通常用中缀语法来书写二元运算符（例如， $x + y .$ 。这样的记法在Lean 中也可以，它其实是柯里化函数应用的语法糖 $( "例如" , sans(a d d) times sans(y) )$ 。

使用 Lean 的一种方法是用 #[#strong[opaque]] 命令声明我们需要的类型和常量。考虑以下声明:

```txt
opaque a : ℤ
opaque b : ℤ
opaque f : ℤ → ℤ
opaque g : ℤ → ℤ → ℤ

#check fun x : ℤ ↦ g (f (g a x)) (g x b)
#check fun x ↦ g (f (g a x)) (g x b)
```

前四行声明了四个常量 \(a、b、f、g\)，它们可用于构成项。最后两行使用 #[#strong[\#check]]命令对项进行类型检查并显示其类型。使用传统的数学符号，最后一行的项应写作$p m b ( x ) |-> p m b ( g ) ( p m b ( f ) ( p m b ( g ) ( p m b ( a ) , p m b ( x ) ) ) , p m b ( g ) ( p m b ( x ) , p m b ( b ) ) )$ 。\# 前缀表示诊断命令:这些命令可用于调试，但我们通常不会将它们保存在 Lean 文件中。

= 1.3 类型检查与类型推断 <section>

当 Lean 在解析一个项时，它会检查该项的类型是否正确。在此过程中，如果省略了绑定变量的类型，它就会尝试推断这些变量的类型，例如 #[#strong[fun x ↦ square \(square x\)]] 中 x 的类型。

对于简单类型论来说，类型检查和类型推断是可判定的问题。诸如重载（多个常量可以重用相同的名称，例如 #[#strong[0 : ℕ]] 和 #[#strong[0 : ℝ]]）等高级特性可能会导致不可判定性\[25\]。Lean 采用务实的、面向计算机科学的方法，并假设如果存在多种可能的类型，则数字 0、1、2、…属于 ℕ 类型。

ug Lean 的类型系统可以表示为一个形式系统。一个#[#strong[形式系统]]由#[#strong[判断]]和用于生成判Derivation Rule断的#[#strong[推导规则]]组成。类型判断的形式为 #[#strong[C ⊢ t : σ]]，表示项 t 在局部语境 C 中具有类型 $bold(frak( O )) _ ( frak( O ) )$ 例如，判断 #[#strong[⊢ abs : ℤ → ℕ]] 表示常数 #[#strong[abs]] 在空的局部语境中具有类型 $ZZ -> NN _ ( circle.tiny )$

局部语境给出了 t 中未受 #[#strong[fun]] 绑定的变量的类型。它用于跟踪由 #[#strong[t 外部]]的绑定器绑定的变量。如果同一个变量 x 被绑定多次，则最后一次出现的变量会覆盖其他变量。例如，判断 #[#strong[x : ℤ, y : ℕ, y : ℤ ⊢ y : ℤ]] 表示变量 y 在局部语境 $( sans(x) ) : ZZ , ( sans(y) ) :$ #[#strong[ℕ, y : ℤ]] 中具有类型 $"乙" 。$

对于简单类型论而言，类型判断由四条类型规则产生，每种项对应一条:


$ frac(l e f t ( upright(C) times upright(C) r i g h t ) times l e f t ( upright(C) times upright(C) r i g h t ), l e f t ( upright(C) times upright(C) r i g h t ) times l e f t ( upright(C) r i g h t )) $



$ overline(sans(V A R)) quad "当" sans(x):sans(o) "是出现在" sans(C) "中最右边的" sans(x) $



$ frac(sans(C F t : o -> tau) wide sans(C F u : o), sans(C F t u : tau)) sans(A P P) $



$ frac(sans(C)"," sans(x):sans(o) v d a s h s a n s (t):sans(tau), sans(C) tack.r (sans(f r o m) times :sans(o) m a p s t o s a n s (t)):sans(o) t o s a n s (tau))sans(F M) $


每条规则都有零个或多个前提（水平线上方）、一个结论（水平线下方），以及可能的一个附加条件（水平线右侧）。前提是类型判断，而附加条件则是规则中出现的数学变量的任意数学条件。为了证明前提，需要继续向上推导，我们稍后就会看到。至于附加条件，我们可以运用所有数学知识来证明它们为真。

前两条规则分别标记为 Cst 和 Var，没有前提，但它们有附加条件，这些条件必须满足才能应用规则。后两条规则以一或两个判断作为前提，并产生一个新的判断。Fun 是唯一修改局部上下文的规则:当我们进入一个匿名函数的函数体 t 时，我们需要记录绑定变量 x 的存在，以及它的类型，以便在 t 中遇到 x 时做好准备。

我们可以使用此规则系统来证明给定项的类型正确，方法是:通过逆向（即向Formal Derivation上）推导并应用规则，构建一个类型判断的#[#strong[形式推导]]。与现实中的树一样，推导树的根节点位于底部。推导的判断出现在根节点处，每个分支都以应用一个无前提的规则结束。规则的应用由水平线和标签表示。以下类型推导确定项 $( sans(f u n) ) ( sans(x) ) : ZZ |-> ( sans(a b s) ) ( sans(x) )$在任意局部上下文 C 中具有类型 #[#strong[ℤ → ℕ]]:


$ frac(sans(C)"," sans(x):sans(Z) tack.r sans(a b s):sans(Z) -> sans(N), sans(C)"," sans(x):sans(Z) tack.r sans(a b s):sans(x):sans(N)) x r i g h t a r r o w (sans(C), sans(x):sans(Z) tack.r sans(x):sans(Z)) sans(A P P) $


从根节点向上阅读证明，注意局部语境是如何贯穿始终的，以及它是如何被 Fun规则扩展的。该规则将 #[#strong[fun]] 绑定的变量移动到局部语境，使得 Var 的应用可以在树的上层进行。如果变量 x 已经在 C 中声明，则在进入 #[#strong[fun]] 表达式后，它将被 $sans(x) : ZZ$覆盖。

总而言之，类型系统由推导规则组成，这些规则可以 \(1\) 用其数学变量的任意值进行实例化，以及 \(2\) 连接起来形成推导树。

下面是第二个示例，这次从一个空的局部语境开始:


$ frac(overline(( sans(x : Z "," y : Z : tack.r sans(x : Z)) )) ^ ( sans(V A R) ), underline(( sans(x : Z tack.r ( sans(f u n y : Z |-> x : Z -> Z))) ))) sans(F u n) underline(( sans(F u n) )) , $


Well-Typed

到目前为止，两个例子都是#[#strong[类型良好的]]。如果我们从一个类型错误的项开始，或者在推导树根部的判断中指定了错误的类型或语境，我们就会发现无法完成推导。推导构成了对项而言类型良好的证明，并且在给定的语境中具有指定的类型。

上述类型系统仅检查项是否类型良好，并不检查类型是否#[#strong[形式良好]]。例如，给定一元类型构造子 #[#strong[List]], #[#strong[List ℤ]]（整数列表的类型）是形式良好的，而 $ZZ op(" sans(L i s t) ")$ 和Ill-formed #[#strong[List List]] 是#[#strong[形式不良]]的。对于简单类型理论，形式良好性检查很容易:只应使用声明的类型构造子，并且每个 n 元类型构造子都应传递恰好为 n 类型的参数。

= 1.4 类型居留 <section>

T I h bit ti ype n a a on

I h bit t n a an

给定一个类型 σ，#[#strong[类型居留]]问题是指在空的局部语境中寻找该类型的一个#[#strong[居留元]]，即一个类型为 σ 的项。这练习看似毫无意义，但正如我们将在第 4 章中看到的那样，这个问题与寻找命题的证明密切相关。类似「寻找一个类型为 σ 的项」这种看似简单的练习，其实是掌握定理证明的好方法。

虽然这个问题总体上是不可判定的，但只要策略得当，我们就能取得很大进展。要创建给定类型的项，请从占位符 \_ 开始，并递归地应用以下两个步骤的组合:

+ 如果类型的形式为 $sigma -> tau$ ，则可能的居留项是一个匿名函数，形式为 #[#strong[fun x :]] $bold(0) |->$ #[#strong[\_]]，其中 \_ 是一个类型为 τ 的缺失项的占位符。Lean 会将 \_ 标记为错误；如果在 Visual Studio Code 中将鼠标悬停在该项上，提示将显示缺失项的类型以及在局部语境中声明的任何变量。
+ 给定一个类型 σ（可以是函数类型），你可以使用任何常量 c 或类型为 $frak( T ) _ ( 1 ) -> dots.c$ $-> tau _ ( eta ) -> sigma$ 的变量 x 来构建一个类型为 σ 的项。对于每个参数，你需要放置一个占位符，从而得到 $" "_(-) dots.c " "_(-) "或" " "_(-) dots.c " "_(-) " "$

占位符可以递归地使用相同的策略来消除。

作为示例，我们将应用该策略来查找以下类型的项:


$ ( alpha -> beta -> gamma ) -> ( ( beta -> alpha ) -> beta ) -> alpha -> gamma $


最初，只有步骤 1 适用，其中:


$ alpha := alpha -> beta -> gamma quad "且" quad tau := (( beta -> alpha ) -> beta ) -> alpha -> gamma $


（回想一下，→ 是右结合的。）这得到了项 $tan theta |-> _ ( - 1 )$ ，它拥有正确的类型，但左边有一个占位符。由于参数 f 的类型为 σ，它是一个函数类型，因此使用名称 f 来表示它是合理的。然后，我们继续递归地处理类型为 τ 的占位符。同样，只有步骤 1可行，因此我们最终得到项 $sans(f u n f g) |-> underline(( p h a n t o m ( sans(f u n f g) ) ))$ ，其中 g 的类型为 $( beta -> alpha ) -> beta$ ，而占位符的类型为 $alpha -> gamma _ ( circle.tiny )$ 步骤 1 的第三次应用得到 $sans(f u n f g a) |-> underline(( p h a n t o m ( sans(f u n f g a) ) ))$ ，其中 a 的类型为 $( frak( a ) ) ,$ ，占位符的类型为 $Y _ ( 0 )$

此时，步骤 1 不再适用。让我们看看步骤 2 是否可行。占位符周围的语境包含以下变量:


$ ( sans(f) : sans(a) -> sans(B) -> sans(v) , sans(g) : ( sans(B) -> sans(a) ) -> sans(B) , sans(a) : sans(a) ) $


= 1.5. 新引入的 Lean 结构总结 <lean>

回想一下，我们正在尝试构建一个 γ 类型的项。我们唯一能用来实现这一点的变量是 f:它接受两个参数并返回一个 γ 类型的值。因此，我们用项 #[#strong[f \_ \_]] 替换占位符，其中，两个新的占位符代表两个缺失的参数。将所有内容放在一起，我们现在得到了项 $sans(f u n f g a) |-> sans(f) _ ( sans(s c r i p t s i z e ( s c r i p t s i z e ( s c r i p t s i z e ( s c r i p t s i z e ( s c r i p t s i z e ( s c r i p t s i z e ( s c r i p t s i z e ( s c r i p t s i z e ( s c r i p t s i z e ( s c r i p t s i z e ( s c r i p t s i z e ( s c r i p t s i z e ( s c r i p t s i z e ( s c r i p t s i z e ( s c r i p t s i z e ( s c r i p t s i z e ( s c r i p t s i z e ( s c r i p t s i z e ( s c r i p t s i z e ( ) ) )( ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )))$ 。

根据 f 的类型，占位符的类型分别为 α 和 $beta _ ( 0 )$ 第一个占位符很容易填充，同样使用步骤 2，只需提供 α 类型的 a，不带任何参数即可。对于第二个占位符，我们将步骤 2 与变量 $sans(g) ,$ 结合使用，它是 β 的唯一来源。由于 g 接受一个参数，因此我们必须提供一个占位符。这意味着我们当前的项是 #[#strong[fun f g a ↦ f a \(g \_\)]]。

我们快完成了。剩下的唯一占位符的类型是 $beta -> alpha$ ，它是 g 的参数类型。应用步骤 1，我们将占位符替换为 #[#strong[fun b ↦ \_]]，其中 \_ 的类型为 $alpha _ ( 0 )$ 在这里，我们可以简单地提供 $( sans(a) ) _ ( sans(o) )$ 。我们的最终项是 fun f $sans(g a) |-> sans(f a) ( sans(g) ( sans(f u n b) |-> sans(a) ) )$ 。

上述推导过程冗长乏味，但却具有确定性:在每个点，步骤 1 或步骤 2 中的其中一项适用，但并非同时适用。一般来说，情况并非总是如此。对于其他一些类型，我们可能会遇到死胡同，需要回溯。我们也可能会完全失败，无处可回溯。

关键在于，项应始终保持语法正确。我们在 Visual Studio Code 中唯一应该看到的红色下划线应该出现在占位符下方。一般来说，开发软件的一个好的原则是，从可以编译的程序开始，进行尽可能小的更改，以获得新的可以编译的程序，并重复此过程，直到程序完成。

= 1.5 新引入的 Lean 结构总结 <lean-1>

在本章和大多数其他章节的末尾，我们都会简要概述本章引入的构造。某些语法具有多重含义，我们将逐步介绍。有关详细信息，请参阅 Lean 4 参考手册 \[1\]、Lean 4 定理证明 \[?\] 教程以及 #[#strong[mathlib]] 文档 1。

#[#strong[诊断命令]]

#[#strong[\#check]] 检查并打印一个项的类型

#[#strong[声明]]

#[#strong[opaque]] 声明一个未指定的新常量或类型

1#link("https://leanprover-community.github.io/mathlib4_docs/")[https:\/\/leanprover-community.github.io\/mathlib4\_docs\/]
