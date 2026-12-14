#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "4. 正向证明", is-chapter: true)

策略证明是逆向进行的。它们从目标开始，将其归约到已有的定理和假设。通常，以正向方式进行证明也是合理的:从已有的定理和假设出发，逐步向我们的目标推进。

Structured Proofs

#[#strong[结构化证明]]就是一种支持这种推理方式的风格。策略证明往往易于编写但难于阅读。大多数用户会结合这两种风格，根据具体情况使用最合适的一种。结构化证明较高的可读性使其深受某些用户的喜爱。

结构化证明是撒在 Lean #[#strong[证明项]]之上的一层语法糖。它们使用 #[#strong[assume]]、#[#strong[have]]、#[#strong[let]] 和 #[#strong[show]] 等关键字来构建，模仿了纸笔形式的证明。所有 Lean 的证明，无论是策略证明还是结构化证明，在系统内部都会被归约成证明项。在第 3 章中，我们已经看到了一些示例:给定假设 #[#strong[ha : a]] 和 #[#strong[hab : a → b]]，项 #[#strong[hab ha]] 即是命题 b 的证明项，因此我们可以写成 #[#strong[hab ha : b]]。定理和假设的名称（例如 #[#strong[ha]] 和 #[#strong[hab]]）也是证明项。沿着这一思路继续，给定 #[#strong[hbc : b → c]]，我们可以为命题 c 构造证明项#[#strong[hbc \(hab ha\)]]。我们可以将 #[#strong[hab]] 视为一个函数，它能将 a 的证明转换为b 的证明，对于 #[#strong[hbc]] 也同理。

结构化证明是 Lean 中的默认方式。它们可以在#[#strong[策略模式]]之外使用。要进入策略模式，我们必须使用 #[#strong[by]] 命令。

Theorem Proving in Lean 4

此处涵盖的概念在 #[#strong[Lean 4 定理证明]]\[2\] 的第 2 至 4 章中有更详细的描述。Nederpelt 和 Geuvers 的教科书 \[22\] 是另一个有用的参考资料。

= 4.1 结构化证明 <section>

作为第一个例子，考虑以下结构化证明:

$( mono(t h e o r e m) quad mono(f s t "_" o f "_" t w o "_" p r o p s) quad : quad ) ( forall sans(a) quad sans(b) quad : quad sans(P r o p) , quad sans(a) quad -> quad sans(b) quad -> quad sans(a) quad : = )$

```txt
fix a b : Prop
assume ha : a
assume hb : b
show a from
  ha
   Quantifier Quantifel Im lication Imptication
```

每个由 ∀#[#strong[量词]]绑定的变量以及#[#strong[蕴涵]]的每个假设，都在证明中通过使用 #[#strong[fix]] 和 #[#strong[assume]]命令显式地引入。可以同时引入多个变量。我们经常会省略变量的类型，特别是当Proposition它们可以从名称中猜出时；然而，我们总是会写出完整的#[#strong[命题]]，并且每行放置一个，Structured Style以提高可读性⸺毕竟，这是#[#strong[结构化风格]]的主要潜在优势之一。结尾处的 #[#strong[show]] … #[#strong[from]] 命令为了可读性重复了要证明的命题，并在关键字 #[#strong[from]] 之后给出证明。此时Goal的#[#strong[目标]]是 #[#strong[a b : Prop, ha : a, hb : b ⊢ a]]。

非正式地，我们可以将证明写为如下形式:

固定一些命题 a 和 b。

假设 \(#[#strong[ha]]\) a 且 \(#[#strong[hb]]\) b 为真。

我们必须证明 a。这根据 #[#strong[ha]] 平凡地得出。

rbitrary but Fixed一些作者会在「命题」之前插入诸如「#[#strong[任意但固定]]」之类的限定词，或者他们会写「令 a 和 b 是某些命题」。所有这些变体都是等价的。此外，我们也可以用「QED」来代替「口」以结束证明。

上述 Lean 证明是非典型的，因为目标的目的出现在#[#strong[假设]]之中。通常，我们必须执行一些中间推理步骤，其形式基本上是「由某某得到某某」。在 Lean 中，每个中间步骤都采用 #[#strong[have]] 命令的形式，如下例所示:

```txt
 theorem prop_comp (a b c : Prop) (hab : a → b) (hbc : b
     → c) :
     a → c :=
   assume ha : a
   have hb : b :=
     hab ha
   have hc : c :=
     hbc hb
   show c from
    hc
非正式地：
```

```txt
假设 (ha) a 为真。
```

= 4.1. 结构化证明 <1>

```txt
由 ha 和 hab，我们得到 (hb) b。
由 hb 和 hbc，我们得到 (hc) c。
我们必须证明 c。这根据 hc 平凡地得出。
```

orward Proo注意这是一个#[#strong[正向证明]]:它从假设 a 开始，逐个定理地向目标定理 c 推进。Modus Ponens#[#strong[肯定前件]]（「从 a 和 #[#strong[a → b]] 推导出 b」）通过简单的并置来表达（例如 #[#strong[hab ha]]）。

一般而言，#[#strong[fix]]–#[#strong[assume]]–#[#strong[show]] 骨架重复了定理的陈述。我们经常会根据目标中的绑定变量来命名固定变量，正如我们在这里所做的那样，但这并不是强制性的。Shadowing此外，避免#[#strong[遮蔽]]已有变量是一个良好的实践。在最后一个 #[#strong[fix]] 或 #[#strong[assume]] 与 #[#strong[show]]之间，我们可以根据需要的论证详细程度，放入任意数量的 #[#strong[have]] 命令。细节可以增加可读性，但提供过多细节可能会令读者难以忍受。

#[#strong[have]] 命令的语法与 #[#strong[theorem]] 相似，但它出现在结构化证明之中。我们也可以将 #[#strong[have]] 视为一个定义。在 #[#strong[have hb : b := hab ha]] 中，右侧的 #[#strong[hab ha]] 是 b 的证明项，而左侧的 #[#strong[hb]] 被定义为该证明项的同义词。从此以后，#[#strong[hb]] 和 #[#strong[hab ha]] 即可互换使用。由于 #[#strong[hb]] 和 #[#strong[hc]] 只被使用了一次，且它们的证明非常简短，专家们往往倾向Inline于将它们#[#strong[内联]]，把 #[#strong[hc]] 替换为 #[#strong[hbc hb]]，然后把 #[#strong[hb]] 替换为 #[#strong[hab ha]]，从而得到:

```txt
theorem prop_comp_inline (a b c : Prop) (hab : a → b)
    (hbc : b → c) :
  a → c :=
  assume ha : a
  show c from
    hbc (hab ha)
```

一个典型的结构化证明具有如下的 #[#strong[fix]]–#[#strong[assume]]–#[#strong[have]]–#[#strong[show]] 格式:

```txt
theorem hr :
    ∀(c₁ : σ₁) … (cₗ : σₗ), P₁ → ⋯ → Pₘ → R :=
  fix (c₁ : σ₁) … (cₗ : σₗ)
  assume h₁ : P₁

  assume hₘ : Pₘ
  have k₁ : Q₁ := …

  have kₙ : Qₙ := …
  show R from …
```

= 4.2 结构化构造 <section>

上一节介绍了用于编写结构化证明的主要命令:#[#strong[fix]]、#[#strong[assume]]、#[#strong[have]] 和 #[#strong[show]]。现在我们更系统地回顾结构化证明的各组成部分。

= 定理或假设 <section>

除了 #[#strong[sorry]] 之外，最简单的结构化证明是定理或假设的名称。如果我们有:

```txt
theorem two_add_two_Eq_four :
    2 + 2 = 4 :=
  by …
```

那么在此之后，定理名称 #[#strong[two\_add\_two\_Eq\_four]] 即可被用作 #[#strong[2 + 2 = 4]] 的证明。例如:

```python
theorem this_time_with_feeling :
    2 + 2 = 4 :=
  two_add_two_Eq_four
```

Instantiate Discharge我们可以将参数传递给定理，以#[#strong[实例化 ∀]] 量词并#[#strong[解除]]假设。假设定理 #[#strong[add\_comm]] Instance #[#strong[\(m n : ℕ\) : add m n = add n m]] 可用，并且我们想要证明它的#[#strong[实例 add 0 n = add n 0]]。这可以通过使用定理名称和两个参数来巧妙地完成:

```txt
theorem add_comm_zero_left (n : ℕ) :
    add 0 n = add n 0 :=
  add_comm 0 n
```

这等价于策略证明 #[#strong[by exact add\_comm 0 n]]，但更为简洁。#[#strong[exact]] 策略可以被看作是 #[#strong[by]] 的逆操作。为何要进入策略模式又立刻离开它呢？

与 #[#strong[exact]] 和 #[#strong[apply]] 一样，定理或假设的陈述会在计算等价的意义下与当前目标进行匹配。这提供了一些灵活性。

#[#strong[fix]]

```txt
fix names : type
```

#[#strong[fix]] 命令将由 ∀ 绑定的量化变量从目标的目的移动到#[#strong[局部语境]]。它是 #[#strong[intro]] 策略的结构化版本。

请注意，Lean 中用于固定变量的标准策略是 #[#strong[fun]]。我们倾向于使用由 #[#strong[LoVelib]]提供的 #[#strong[fix]]，作为一个更具可读性的替代方案。我们将把 #[#strong[fun]] 保留用于指定匿名函数。

= 4.2. 结构化构造 <1>

= assume <assume>

```txt
assume name : proposition
```

#[#strong[assume]] 命令将最前面的假设从目标的目的移动到局部语境中。它可以被看作是 #[#strong[intro]] 策略的结构化版本。

请注意，Lean 中用于陈述假设的标准策略是 #[#strong[fun]]。我们倾向于使用由 #[#strong[LoVelib]]提供的 #[#strong[assume]]，作为一个更具可读性的替代方案。我们将把 #[#strong[fun]] 保留用于指定匿名函数。

= have <have>

#[#strong[have]] 名称 : 命题 #[#strong[:=]]

证明

#[#strong[have]] 命令允许我们陈述并证明一个中间定理，该定理可以引用之前由 #[#strong[fix]]、Tactical #[#strong[assume]] 和 #[#strong[have]] 引入的名称。证明过程可以是#[#strong[策略式的]]，也可以是结构化的。通常，我们倾向于使用结构化证明来勾勒主要论证过程，而在证明子目标或无关紧要的中间步骤时则求助于策略式证明。

当我们将参数传递给定理名称时，会出现另一种混合情况。例如，给定 #[#strong[hab : a → b]] 和 #[#strong[ha : a]]，策略 #[#strong[exact hab ha]] 将证明目标 #[#strong[⊢ b]]。在这里，#[#strong[hab ha]] 是一个嵌套在策略内部的证明项。

= let <let>

#[#strong[let]] 名称\[:类型\]#[#strong[:=]] 项

#[#strong[let]] 命令引入一个新的#[#strong[局部定义]]。它可以用于为证明后续部分多次出现的复杂Computable Data对象命名。它与 #[#strong[have]] 类似，但它是为#[#strong[可计算数据]]而不是证明设计的。展开或引入一ζ-conversion个 #[#strong[let]] 对应于#[#strong[ζ-变换]]（第 3.2 节）。

构造「#[#strong[let]] 名称「:类型:= 项」之后必须跟随换行符或分号（;\)。

= show <show>

#[#strong[show]] 命题 #[#strong[from]]

证明

#[#strong[show]] 命令允许我们重复要证明的目标，这可以起到文档的作用。它还允许我们在计算等价的意义下改写目标。如果我们不想重复目标且不需要改写它，可以直接写证明，而不必使用「#[#strong[show]] 命题 #[#strong[from]] 证明」的语法。证明可以是策略式的，也可以是结构化的。

= 4.3 关于联结词和量词的正向推理 <section>

Logical Connectives Quantifier

以正向方式对#[#strong[逻辑联结词]]和#[#strong[量词]]进行推理，使用的是与策略模式（第 3.3 节）相Introduction and Elimination Rules Conjunction同的#[#strong[引入和消去规则]]。通过几个例子可以初步体会其风格。让我们从#[#strong[合取]]开始:

```txt
theorem And_swap (a b : Prop) :
    a ∧ b → b ∧ a :=
  assume hab : a ∧ b
  have ha : a :=
    And.left hab
  have hb : b :=
    And.right hab
  show b ∧ a from
    And.intro hb ha
```

即便是不了解 #[#strong[And.left]] 等含义的读者，也能理解我们是从 #[#strong[a ∧ b]] 中提取出 a和 b，然后将它们重新组合为 #[#strong[b ∧ a]]。数学家们理解这一证明可能比理解其对应的策略证明要容易得多:

```txt
theorem And_swap_tactical (a b : Prop) :
    a ∧ b → b ∧ a :=
  by
    intro hab
    apply And.intro
    apply And.right
    exact hab
    apply And.left
    exact hab
```

一般来说，逆向证明更容易「不假思索地」推导出来，而且证明助手提供的大多数自动化功能也是逆向工作的。这很有道理:假设你是在调查谋杀案的马普尔小姐或赫尔克里·波洛。逆向调查会从犯罪现场开始，尝试提取线索，将少数嫌疑人与犯罪联系起来。相比之下，正向调查可能会从询问多达 80 亿人开始，以确定他们是否有不在场证明。哪种方法更有可能成功？

接下来的例子涉及到#[#strong[单点规则]]。在绑定变量实际上只能取一个值时，这些定理可以用来消去量词。例如，命题 #[#strong[∀n, n = 666 → beast ≥ n]] 可以简化为 #[#strong[beast ≥ 666]]。下面的定理证明了这种简化的合理性:

```verilog
theorem Forall.one_point {α : Type} (t : α) (P : α →
   Prop) :
    (∀x, x = t → P x) ↔ P t :=
```

```txt
Iff.intro
  (assume hall : ∀x, x = t → P x
   show P t from
     by
       apply hall t
       rfl)
  (assume hp : P t
   fix x : α
   assume heq : x = t
   show P x from
     by
       rw [heq]
       exact hp)
```

证明过程看起来可能有些令人生畏，但其实并不难。关键在于一步步来。起初，Equivalence我们观察到目标是一个#[#strong[等价式]]，于是我们写下:

```txt
Iff.intro (_) (_)
```

其中 #[#strong[Iff.intro]] 是 ↔ 的引入规则（第 3.3 节）。Placeholders

两个#[#strong[占位符]]对于使证明格式良好非常重要。我们使用圆括号是因为我们强烈怀疑子证明是非平凡的。由于证明基本上就是项，也就是程序，我们在第 1.4 节给出的建议在此同样适用，只需作相应调整（mutatis mutandis）:

关键在于，proof 应始终保持语法正确。我们在 Visual Studio Code 中唯一应该看到的红色下划线应该出现在占位符下方。一般来说，开发 proof的一个好的原则是，从可以编译的 proof 开始，进行尽可能小的更改，以获得新的可以编译的 proof，并重复此过程，直到 proof 完成。

goa将鼠标悬停在第一个占位符上，会显示对应的#[#strong[子目标]]。我们可以看到 Lean 期望Skeleton得到 #[#strong[⊢ \(∀x, x = t → P x\) → P t]] 的证明，于是我们提供了一个合适的#[#strong[骨架]]。蕴涵的结构化证明由 #[#strong[assume]] 后跟 #[#strong[show]] 组成:

```txt
Iff.intro
  (assume hall : ∀x, x = t → P x
   show P t from
    _)
  (_)
```

剩余的每一个占位符都可以用结构化证明或策略证明来替代。为了消除第一个Instance占位符，我们进入策略模式，并将假设 #[#strong[∀x, x = t → P x]] 的#[#strong[实例t = t → P t]] 应用于Proof Obligation目标 #[#strong[⊢ P t]]。这留下了#[#strong[证明义务 t = t]]，我们可以使用 #[#strong[rfl]] 策略来完成它:

```txt
Iff.intro
  (assume hall : ∀x, x = t → P x
   show P t from
     by
       apply hall t
       rfl))
  (_)
```

第二个占位符代表 #[#strong[⊢ P t → ∀x, x = t → P x]]。为了消除它，我们根据第一个蕴涵的假设编写 #[#strong[assume]]，为 ∀ 编写 #[#strong[fix]]，为第二个蕴涵的假设编写 #[#strong[assume]]，并为结论编写 #[#strong[show]]:

```txt
(assume hp : P t
 fix x : α
 assume heq : x = t
 show P x from
   _)
```

#[#strong[show]] 的证明是策略式的:我们将 #[#strong[⊢ P x]] 中的 x 重写为 t，得到 #[#strong[⊢ P t]]，这与假设 #[#strong[hp]] 相符:

```txt
(assume hp : P t
 fix x : α
 assume heq : x = t
 show P x from
   by
     rw [heq]
     exact hp)
```

让我们检查一下单点规则在我们的引导示例上是否真的有效:

```txt
theorem beast_666 (beast : ℕ) :
    (∀n, n = 666 → beast ≥ n) ↔ beast ≥ 666 :=
  Forall.one_point _ _
```

它确实有效。除了 #[#strong[Forall.one\_point \_ \_]]，我们也可以写成 #[#strong[Forall.one\_point 666 \(fun m ↦ beast ≥ m\)]]。

最后，∃ 的单点规则演示了如何在结构化证明中使用 ∃ 的引入和消去规则:

```txt
theorem Exists.one_point {α : Type} (t : α) (P : α →
   Prop) :
    (∃x : α, x = t ∧ P x) ↔ P t :=
  Iff.intro
```

= 4.3. 关于联结词和量词的正向推理 <1>

```txt
(assume hex : ∃x, x = t ∧ P x
 show P t from
   Exists.elim hex
     (fix x : α
      assume hand : x = t ∧ P x
      have hxt : x = t :=
        And.left hand
      have hpx : P x :=
        And.right hand
      show P t from
        by
          rw [←hxt]
          exact hpx))
(assume hp : P t
 show ∃x : α, x = t ∧ P x from
   Exists.intro t
     (have tt : t = t :=
        by rfl
      show t = t ∧ P t from
        And.intro tt hp))
```

虽然证明看起来可能有些复杂，但它的开发过程基本上是不假思索的，使用了与 ∀ 单点规则证明相同的步骤。

首先，我们使用 ↔ 的引入规则:

```txt
Iff.intro (_) (_)
```

对于第一个占位符，我们需要在假设 #[#strong[∃x : α, x = t ∧ P x]] 下提供 #[#strong[P t]] 的证明。因此，我们将证明骨架展开为:

```txt
Iff.intro
  (assume hex : ∃x : α, x = t ∧ P x
   show P t from
    _)
  (_)
```

此时，我们想要从假设 #[#strong[hex]] 中提取 x 的#[#strong[见证]]。为了达到这个目的，我们使用 ∃的消去规则:

```txt
Iff.intro
  (assume hex : ∃x : α, x = t ∧ P x
```

```txt
  show P t from
   Exists.elim hex (_))
(_)
```

第一个占位符需要子目标 #[#strong[⊢ ∀x, x = t ∧ P x → P t]] 的证明。我们先把它勾勒出来:

```txt
Iff.intro
  (assume hex : ∃x : α, x = t ∧ P x
   show P t from
     Exists.elim hex
       (fix x : α
        assume hand : x = t ∧ P x
        show P t from
         _))
  (_)
```

请注意子证明是如何镜像子目标的:#[#strong[fix]] 对应 ∀，#[#strong[assume]] 对应 → 的假设，而#[#strong[show]] 对应 → 的结论。现在我们可以访问见证 x 及其特征属性 #[#strong[x = t ∧ P x]]。

接下来，我们使用 #[#strong[have]] 命令和 ∧ 的消去规则（#[#strong[And.left]] 和#[#strong[And.right]]）提Conjuncts取 #[#strong[x = t ∧ P x]] 的两个#[#strong[合取项]]:

```txt
   Iff.intro
     (assume hex : ∃x : α, x = t ∧ P x
      show P t from
        Exists.elim hex
          (fix x : α
           assume hand : x = t ∧ P x
           have hxt : x = t :=
             And.left hand
           have hpx : P x :=
             And.right hand
           show P t from
            _))
    (_)
现 可 P t t x 应用假设 P x： 在我们 以尝试证明 。我们将  重写为 ，并
```

```txt
Iff.intro
  (assume hex : ∃x : α, x = t ∧ P x
   show P t from
     Exists.elim hex
```

= 4.3. 关于联结词和量词的正向推理 <2>

```clojure
(fix x : α
 assume hand : x = t ∧ P x
 have hxt : x = t :=
   And.left hand
 have hpx : P x :=
   And.right hand
 show P t from
   by
     rw [←hxt]
     exact hpx))
```

对于剩余的占位符，我们首先根据子目标 #[#strong[⊢ P t → ∃x : α, x = t ∧ P x]] 提供一个证明骨架:

```txt
(assume hp : P t
 show ∃x : α, x = t ∧ P x from
  _)
```

然后我们使用 ∃ 的引入规则提供见证 t:

```txt
(assume hp : P t
 show ∃x : α, x = t ∧ P x from
   Exists.intro t (_))
```

接下来是更多的样板代码:

```clojure
(assume hp : P t
 show ∃x : α, x = t ∧ P x from
   Exists.intro t
     (show t = t ∧ P t from
       _))
```

最后的合取项 #[#strong[t = t ∧ P t]] 很容易证明:其左侧通过#[#strong[自反性]]得出，而右侧仅仅是假设 #[#strong[hp]]。最后，我们得到:

```txt
(assume hp : P t
 show ∃x : α, x = t ∧ P x from
   Exists.intro t
     (have tt : t = t :=
        by rfl
      show t = t ∧ P t from
        And.intro tt hp))
```

为了开发上述结构化证明，我们使用了与展示类型的#[#strong[居留元]]（第 1.4 节）时大致相同的步骤，将函数箭头理解为蕴涵。这两个步骤之间的相似性并非巧合，正如我们将在第 4.7 节中看到的那样。

= 4.4 计算式证明 <section>

在非正式数学中，我们经常将证明表示为等式、不等式或等价式的#[#strong[传递链]]（例Calculational Proofs如 #[#strong[a = b = c]]、#[#strong[a ≥ b ≥ c]] 或 #[#strong[a ↔ b ↔ c]]）。在 Lean 中，此类#[#strong[计算式证明]]由 #[#strong[calc]] 命令提供支持，该命令提供了一种轻量级语法，并负责为等式及算术比较运算符等Preregistered RelationsTransitivity Theorems#[#strong[预注册关系]]应用#[#strong[传递性定理]]。

其通用语法如下:

```txt
calc
  0 运算符 1  1 :=
   证明1
   运算符 2 项 2 :=
   2

  _ 运算符 n 项 n :=
   证明n
```

下划线（\_）是语法的一部分。每个证明 i 证明了陈述 项 #[#strong[i-1]] 运算符 $bold(i)$ 项 i。Compatible运算符 $upright(~ i ~)$ 不必完全相同，但它们必须彼此#[#strong[兼容]]。例如，=、\< 和 ≤ 是兼容的，而 \> 和\< 则不兼容。

下面是一个简单的例子:

```txt
theorem two_mul_example (m n : ℕ) :
    2 * m + n = m + n + m :=
  calc
    2 * m + n = m + m + n :=
      by rw [Nat.two_mul]
     = m + n + m :=
      by ac_rfl
```

数学家们（假设他们愿意为这样一个平凡的结论提供证明）可能会将上述证明大致写成如下形式:

$2 times m + n = ( m + n ) + n$

```txt
     （因为 2 * m = m + m）
      Associativity Commutativity
（通过 + 的结合律和交换律）
                 □
```

= 4.5. 使用策略进行正向推理 <section>

在 Lean 证明中，下划线代表项 #[#strong[\(m + m\) + n]]，如果我们不使用 #[#strong[calc]] 来编写证明，我们就不得不重复写出该项:

```txt
theorem two_mul_example_have (m n : ℕ) :
    2 * m + n = m + n + m :=
  have hmul : 2 * m + n = m + m + n :=
    by rw [Nat.two_mul]
  have hcomm : m + m + n = m + n + m :=
    by ac_rfl
  show _ from
    Eq.trans hmul hcomm
```

请注意，使用 #[#strong[have]] 还需要我们显式地调用 #[#strong[Eq.trans]]，并为这两个中间步骤命名。

= 4.5 使用策略进行正向推理 <1>

许多用户更喜欢#[#strong[策略模式]]而非结构化证明。但即使在策略模式下，以正向方式进行推理、混合正向和逆向推理步骤也是非常有用的。结构化证明命令 #[#strong[have]]、#[#strong[let]]和 #[#strong[calc]] 也可以作为策略使用，这使得上述操作成为可能。

下面的例子在一个我们已经见过好几次的定理上演示了 #[#strong[have]] 和 #[#strong[let]] 策略:

```ocaml
theorem prop_comp_tactical (a b c : Prop) (hab : a → b)
    (hbc : b → c) :
    a → c :=
  by
    intro ha
    have hb : b :=
      hab ha
    let c' := c
    have hc : c' :=
      hbc hb
    exact hc
```

= have <have-1>

```txt
have 名称 : 命题 :=
 证明
```

#[#strong[have]] 策略允许我们在策略模式下陈述并证明一个中间定理。之后，该定理在Goal State#[#strong[目标状态]]中可用作一个假设。

#[#strong[let]]

```txt
let 名称[：类型]:= 项
```

#[#strong[let]] 策略允许我们在策略模式下引入一个局部定义。之后，所定义的符号及其定义在目标状态中可用。

#[#strong[calc]]

```lisp
calc
  0 运算符 1  1 :=
   1
   运算符 2 项 2 :=
   2

  运算符 n 项 n :=
   n
```

#[#strong[calc]] 策略允许我们在策略模式下进入计算式证明（第 4.4 节）。该策略与同名的结构化证明命令具有相同的语法。我们可以将作为策略的 #[#strong[calc]] …看作是作为上述结构化证明命令的 #[#strong[apply \(exact calc]] …\) 的别名。

= 4.6 依值类型 <section>

Dependent Type Dependent Type Theory

#[#strong[依值类型]] 是#[#strong[依值类型论]]这一系列逻辑系统的定义性特征。虽然你可能不熟悉这个术语，但你很可能以某种形式熟悉这个概念。

考虑一个函数 #[#strong[pick]]，它接受一个#[#strong[自然数n]]（即来自 $NN = \{ 0, 1, 2, dots.h \}$ 的一个值），并返回一个介于 0 和 n 之间的自然数。直观上，#[#strong[pick n]] 的类型应该是#[#strong[{0,]] $1 , dots.h , n \}$ （即由所有满足 #[#strong[i ≤ n]] 的自然数组成的类型）。在 Lean 中，这个类型写为 #[#strong[{i : ℕ]] $sqrt(1) i <= n j .$ 。这就是 #[#strong[pick n]] 的类型。具有数学背景的读者可能会倾向于将Index Indexed Family of Terms #[#strong[pick]] 看作一个由 ℕ #[#strong[索引]] 的 #[#strong[索引项族]]:


$ ( upright(p i c k) sans(n) : \{ upright(i) : sans(N) "//" upright(i) <= sans(n) \} ) _ ( sans(n) : sans(N) ) $


其中每个项的类型都依赖于索引 ⸺ 例如，#[#strong[pick 5 : {i : ℕ \/\/ i ≤ 5}]]。但是 #[#strong[pick]]本身的类型是什么呢？我们希望表达 #[#strong[pick]] 是一个函数，它接受一个参数 $n : NN$ ，并返回一个类型为 $\{ i : NN "//" i <= n \}$ 的值。为了体现这一点，我们可以写作:


$ mono(p i c k : ( n : N ) -> ( i : N "//" i <= n ) ) $


这是一个依值类型:结果的类型依赖于参数 n 的值。（变量名 n 本身是无关紧要的；我们也可以写成 m 或 $x _ ( 0 )$

= 4.6. 依值类型 <1>

除非另有说明，否则「依值类型」指的是依赖于一个（非类型）项的类型，如上所示，其中 #[#strong[n : ℕ]] 是项，而 $\{ i : NN "//" i <= n \}$ 是依赖于它的类型。但是:

类型也可以依赖于另一个类型⸺例如，类型构造子 #[#strong[List]]，其#[#strong[η-展开]]的变体Domain and Codomain Polymorphic Type $( f u n ) ( frak( a ) ) : ( T y p e ) |-> ( L i s t ) ( frak( a ) )$ ，或者具有相同#[#strong[定义域和陪域]]的函数的#[#strong[多态类型 fun]] $( frak( a ) ) : ( sans(T y p e) ) |-> ( frak( a ) ) -> ( frak( a ) ) _ ( circle.tiny )$

项可以依赖于类型⸺例如，多态恒等函数f $( F u n ) ( frak( a ) ) : ( T y p e ) |-> ( f u n ) ( x ) : ( frak( a ) ) |-> ( x ) _ ( circle.tiny )$

当然，项也可以依赖于项⸺例如， $( f u n n ) : ( N ) |-> n + 2 _ ( 0 )$综上所述，#[#strong[fun x ↦ t]] 共有四种情况:

#table(
  columns: 3,
  [函数体\(t\)], [参数\(x\)], [描述], [项], [依赖于 项], [简单类型入-送式], [类型], [依赖于 项], [狭义的依值类型], [项], [依赖于 类型], [PolyghicTermrm], [类型], [依赖于 类型], [Poly多类型构造子ctor]
)

$sans(A - C u b e) quad sans(A x e s)$最后三行对应于 Henk Barendregt 的 #[#strong[λ-立方]]的三条轴。1

第 1.3 节中介绍的 App 和 Fun 规则必须经过#[#strong[泛化]]，才能适用于依值类型:


$ frac(sans(C) tack.r sans(t) : ( sans(x) : sans(o) ) -> sans(tau) [ sans(x) ] wide sans(C) tack.r sans(u) : sans(o), sans(C) tack.r sans(t) sans(u) : sans(tau) [ sans(u) ]) sans(A p p) ^ ( ' ) ( sans(C) , sans(x) : sans(o) tack.r sans(t) : sans(tau) [ sans(x) ] ) sans(F u n) ^ ( ' ) $


记号 $tau [ x ]$ 代表一个可能包含 x 的类型，而 #[#strong[τ\[u\]]] 代表将其中所有出现的 x 替换为 u 后得到的相同类型。

当 x 不出现在 #[#strong[τ\[x\]]] 中时，就出现了简单类型的情况。此时，我们可以简单地将 $( sans(x) : sans(o) ) ->$ 写为 $sigma -> _ ( circle.tiny )$ 我们所熟悉的记号 $sigma -> tau$ 等价于 $( "_" : circle.tiny ) -> tau _ ( circle.tiny )$ 很容易验证，当 x 不出现在 $tau [ x ]$ 中时， $sans(A P P ^ ( ' ))$ 和 $sans(F U N ^ ( ' ))$ 与 App 和 Fun 是重合的。

下面的例子演示了 $sans(A P P ^ ( ' ))$


$ frac(tack.r sans(p i c k) : ( sans(n) : sans(N) ) -> ( mono(i) : sans(N) m a t h b i n ( "//" ) mono(i) <= sans(n) ) quad tack.r sans(5) : sans(N), tack.r sans(p i c k) sans(5) : ( mono(i) : sans(N) m a t h b i n ( "//" ) mono(i) <= sans(5) ) ) sans(A p p) ^ ( ' ) $


1#link("https://en.wikipedia.org/wiki/Lambda_cube")[https:\/\/en.wikipedia.org\/wiki\/Lambda\_cube]

下一个例子演示了FuN':


$ frac(frac(alpha c o l o n sans(T y p e) sans("," x) : sans(alpha) tack.r sans(x) : sans(alpha), sans(alpha) c o l o n sans(T y p e) tack.r ( sans(f u n) sans(x) : sans(alpha) |-> sans(x) ) : sans(alpha) -> sans(alpha)), tack.r ( sans(f u n) sans(alpha) c o l o n sans(T y p e) |-> sans(f u n) sans(x) : sans(alpha) |-> sans(x) ) : ( sans(alpha) : sans(T y p e) ) -> sans(alpha) -> sans(alpha)) sans(F u n) ^ ( ' ) $


这一图景并不完整，因为我们只检查了项⸺即冒号（:）左侧的实体⸺是否类型正确。冒号右侧的实体⸺ 即类型⸺ 也应该使用相同的类型系统进行检查。例如，#[#strong[Nat.succ]] 的类型是 #[#strong[ℕ → ℕ]]，其类型是 #[#strong[Type]]。类型的类型（例如 #[#strong[Type]] 和Universe #[#strong[Prop]]）被称为#[#strong[宇宙]]。我们将在第 12 章中更深入地研究它们。

Universal QuantificationDependent Type

值得注意的是，#[#strong[全称量化]]仅仅是#[#strong[依值类型]]的一个别名:#[#strong[∀x : σ, τ]] 是 $( sans(x) : sans(o) ) ->$ τ 的缩写。这一点在下文中会变得更加清晰。

= 4.7 PAT 原理 <pat>

你可能已经注意到，同样的符号 → 既用于#[#strong[蕴含]]（例如 #[#strong[False → True]]），也作为Type Constructor Context函数的#[#strong[类型构造子]]（例如 #[#strong[ℤ → ℕ]]）。如果没有#[#strong[语境]]，我们无法分辨 #[#strong[a → b]] 是指一个定义域为 a 且陪域为 b 的函数类型，还是命题「a 蕴含 $( sans(b) ) _ ( p e r p ) ,$

事实证明，这两个概念不仅在形式上「看起来」相同，它们「确实」是同一个东PAT Principle西。这被称为 #[#strong[PAT 原理]]，其中 PAT 是一个双重助记词:


$ upright(P A T) = frac(upright(P r o p o s i t i o n s) quad upright(a s) quad upright(T y p e s), upright(P A T)) = frac(upright(P r o s f s) quad upright(a s) quad, upright(P A T)) $


此外，由于类型也是项，这也意味着命题也是项。然而，PAT 并不是一个四重助Proofs as Types记词（ PAT = , 证明即类型）。另请注意，并非所有类型都是命题，也并非所有项都是证明。

通过使用项和类型来表示证明和命题，依值类型论实现了概念上的极大精简。问题


$ $sans(T H)$ "是" P "的证明吗" ? j $


变得等同于

「项 H 的类型是 P 吗？」

因此，在 Lean 内部，并没有专门的证明检查器，只有类型检查器。证明由类型检查器进行检查。

让我们逐一回顾这些主要实体。我们使用数学变量 σ 和 τ 表示类型；使用 P 和Q 表示命题；使用 t、u 和 x 表示项；使用 h、G 和 H 表示证明。

从「命题即类型」开始，对于类型，我们有:

```txt
theorem case_4 :              theorem case_5 :
    P → Q :=                      ∀x : σ, Q[x] :=
  assume h : P                  fix x : σ
  show Q from                   show Q[x] from
    H[h]                          H[x]
```

= 4.7. PAT 原理 <pat-1>

#[#strong[σ → τ]] 是从 σ 到 τ 的函数类型。

#[#strong[\(x : σ\) → τ\[x\]]] 是从 #[#strong[x : σ]] 到 #[#strong[τ\[x\]]] 的依值函数类型。

相比之下，对于命题，我们有:

#[#strong[P → Q]] 可以读作「P 蕴含 Q」，或读作将 P 的证明映射到 Q 的证明的函数类型。

#[#strong[∀x : σ, Q\[x\]]] 可以读作「对于所有的 x，#[#strong[Q\[x\]]]」，或读作类型为 #[#strong[\(x : σ\) → Q\[x\]]] 的函数类型，它将类型为 σ 的值 x 映射到 #[#strong[Q\[x\]]] 的证明。

继续看「证明即项」，对于项，我们有:

常量是一个项。

变量是一个项。

#[#strong[t u]] 是函数 t 对参数 u 的应用。

#[#strong[fun x ↦ t\[x\]]] 是一个将 x 映射到 #[#strong[t\[x\]]] 的函数。

相比之下，对于证明（即证明项），我们有:

定理或假设的名称是一个证明。

#[#strong[H t]] 是一个证明，它通过项 t 对证明 H 陈述中的首个 ∀ 量词进行#[#strong[实例化]]。

#[#strong[H G]] 是一个证明，它通过证明 G #[#strong[解除]]了 H 陈述中的首个前提。这种操作被称为Modus Ponens#[#strong[肯定前件]]。

#[#strong[fun h : P ↦ H\[h\]]] 是 #[#strong[P → Q]] 的一个证明，前提是对于所有 #[#strong[h : P]]，#[#strong[H\[h\]]] 都是 Q 的证明。

#[#strong[fun x : σ ↦ H\[x\]]] 是 #[#strong[∀x : σ, Q\[x\]]] 的一个证明，前提是对于所有 #[#strong[x : σ]]，H #[#strong[\[x\]]] 都是 #[#strong[Q\[x\]]] 的证明。

最后两种情况由FuN'规则支持。与原始证明项不同，在结构化证明中，我们会使用 #[#strong[assume]] 或 #[#strong[fix]] 来代替 #[#strong[fun]]，且为了可读性，我们通常还想使用 #[#strong[show]] 重复一遍结论，如下所示:

依值类型论的术语可能会让人感到相当困惑，因为某些词具有狭义和广义之分。下面的图表展示了重要词汇的各种含义:

#image("/images/inline-002.jpg", alt: "")

从广义上讲，任何表达式都是一个项，任何可能出现在#[#strong[类型判断]]（:）右侧的表达Type式都是一个#[#strong[类型]]，而任何出现在类型判断右侧，且其左侧为一个类型的表达式，都Universe是一个#[#strong[宇宙]]。这与将 #[#strong[t : u]] 读作「t 的类型为 u」以及宇宙是类型的类型这一概念是一致的。

根据 PAT 原理，一些 Lean 命令虽然有两个名称，但本质上是相同的。#[#strong[fix]] 和#[#strong[assume]] 就是这种情况；事实上，它们都是 #[#strong[LoVelib]] 中 #[#strong[fun]] 的别名。

还有一些成对出现的命令，其行为略有不同，例如 #[#strong[def]]\/#[#strong[theorem]] 和 #[#strong[let]]\/#[#strong[have]]。根本区别在于:当我们定义某个函数或数据时，我们不仅关心其类型，还关心其函数体⸺ 也就是行为。另一方面，一旦我们证明了一个定理，证明本身就变得Irrelevant Proof Irrelevance#[#strong[无关紧要]]了。唯一重要的是#[#strong[存在]]一个证明。我们将在第 12 章回到#[#strong[证明无关性]]这一话题。

下表总结了策略证明、结构化证明和#[#strong[原始证明项]]之间的区别:

#table(
  columns: 3,
  [策略证明], [结构化证明], [原始证明项], [intro x], [fix x : τ], [fun x ↦], [intro h], [assume h : P], [fun h ↦], [have k := H], [have k := H], [\(fun k ↦ …\) H], [let x := t], [let x := t], [\(fun x ↦ …\) t], [exact \(H : P\)], [show P from H], [H : P], [calc], [calc], [calc]
)

注意，后跟 u 的 #[#strong[let x := t]] 本质上是编写 #[#strong[\(fun x ↦ u\) t]] 的一种方式，只不Reduction过 β-#[#strong[归约]]被禁用了。

= 4.8 通过模式匹配与递归进行归纳 <section>

在第 3.6 节中，我们回顾了使用 #[#strong[induction]] 策略来进行归纳证明的方法。另PAT Principle一种更灵活的风格依赖于模式匹配和 #[#strong[PAT 原理]]。Reverse

回想一下在第 2.2.3 节末尾给出的列表#[#strong[反转]]的定义:

```txt
def reverse {α : Type} : List α → List α
  | []     => []
  | x :: xs => reverse xs ++ [x]
```

事实上，#[#strong[reverse]] 在 Lean 的标准库中以 #[#strong[List.reverse]] 的形式存在，其定义更高效，但对于推理来说不那么方便。一个值得证明的有用性质是 #[#strong[reverse]] 是它自身的逆:对于所有列表 #[#strong[xs]]，均有 #[#strong[reverse \(reverse xs\) = xs]]。然而，如果我Induction Step们尝试通过归纳法证明它，很快就会遇到障碍。其#[#strong[归纳步骤]]为:

```txt
     : ∀xs, reverse (reverse xs) = xs ⊢ reverse (reverse xs ++ [x]) = x ::
ihxs
```

请注意，在这个双重 #[#strong[reverse]] 的「夹层」中出现了令人不悦的 #[#strong[++ \[x\]]]。我们需要一种方法将外层的 #[#strong[reverse]]「分配」到 #[#strong[++]] 上，以获得一个能与归纳假设左侧匹配的项。诀窍是证明并使用以下定理:

```txt
theorem reverse_append {α : Type} :
    ∀xs ys : List α,
      reverse (xs ++ ys) = reverse ys ++ reverse xs
  | [],     ys => by simp [reverse]
  | x :: xs, ys => by simp [reverse, reverse_append xs]
```

该定理的证明与其说是证明，倒不如说更像是一个递归函数的定义。左侧的模Constructor式 #[#strong[\[\]]] 和 #[#strong[x :: xs]] 对应于 ∀ 量化变量 #[#strong[xs]] 的两个#[#strong[构造子]]。在每个 #[#strong[=\>]] 符号的右侧是对应情况的证明。我们可以进行模式匹配的变量是那些出现在 ∀ 量词中的变量，按出现顺序排列（此处为 #[#strong[xs]] 和 #[#strong[ys]]）。在归纳步的证明内部，归纳假设使用的名称与我们正在证明的定理名称相同（#[#strong[reverse\_append]]）。

我们显式地将 #[#strong[xs]] 作为参数传递给归纳假设。这限制了该假设，使其仅适用于#[#strong[xs]] 而不适用于其他列表。特别是，这确保了定理不会应用于 #[#strong[x :: xs]]，否则会导致循环证明:「为了证明 #[#strong[reverse\_append \(x :: xs\)]]，请使用 #[#strong[reverse\_append \(x :: xs\)]]」。Lean 的终止性检查器会发现该证明是非良基的并报错，但我们希望避免这种情况。此外，显式参数 #[#strong[xs]] 也可以作为文档，实际上是在说:「我们需要的该定理的唯一递归实例是在 #[#strong[xs]] 上的实例」。

作为参考，#[#strong[策略式证明]]如下:

```txt
theorem reverse_append_tactical {α : Type} (xs ys : List
   α) :
```

```txt
  reverse (xs ++ ys) = reverse ys ++ reverse xs :=
by
  induction xs with
  | nil           => simp [reverse]
  | cons x xs' ih => simp [reverse, ih]
```

如果我们用 #[#strong[\[y\]]] 代替 #[#strong[ys]]，该定理同样是可证明且有用的。但尽可能一般地陈述定理是一个好习惯，这会使库更具可重用性。此外，在归纳证明中，为了获得足够强的归纳假设，这通常是必需的。一般而言，寻找合适的归纳方式和定理需要思考和创造力。

Lean 支持对多个变量同时进行模式匹配（例如上面的 #[#strong[xs]] 和 #[#strong[ys]]）。此时模式之间用逗号分隔。其一般格式为:

```txt
theorem name (参数 1 : 类型 1) . . . (参数 m : 类型 m) :
    语句
  | 模式 1 => 证明 1

  | 模式 n => 证明 n
```

注意它与 #[#strong[def]] 的语法（第 2.2 节）有很强的相似性。事实上，这两个命令几乎完Opaque Transparent全相同，但 #[#strong[theorem]] 认为定义的项或证明是#[#strong[不透明]]的，而 #[#strong[def]] 则保持其#[#strong[透明]]。由于一旦定理被证明，实际的证明就不再重要了（第 12 章），因此稍后无需对其进行展开。#[#strong[let]] 和 #[#strong[have]] 之间也存在类似的区别。

根据 PAT 原理，通过模式匹配和递归进行的归纳证明等同于一个递归#[#strong[证明项]]。当我们调用归纳假设时，实际上只是在递归地调用一个递归函数。这解释了为什么归纳假设与我们证明的定理同名。Lean 的终止性检查器被用来建立归纳证明的良基性。

有了 #[#strong[reverse\_append]] 定理，我们可以回到最初的目标:

通过模式匹配和递归进行归纳在 Lean 用户中很受欢迎。它的主要优点是语法方Well-founded Induction Structural Induction便，且支持#[#strong[良基归纳]]，这比 #[#strong[induction]] 策略（第 3.7 节）提供的#[#strong[结构归纳]]更强大。然而，在本指南中，我们不需要良基归纳的全部威力。此外，出于微妙的逻辑原因，Inductive Predicates通过模式匹配和递归进行的归纳不适用于#[#strong[归纳谓词]]，这也是第 6 章的主题。基于这些原因，我们通常更喜欢使用 #[#strong[induction]] 策略。

= 4.9 新引入的 Lean 结构总结 <lean>

#[#strong[证明命令]]

```txt
assume      声明假设
calc        通过传递性组合证明
```

= 4.9. 新引入的 Lean 结构总结 <lean-1>

#table(
  columns: 2,
  [fix], [固定变量], [have], [声明中间定理], [let], [引入局部定义], [show], [声明目标], [策略], [], [calc], [通过传递性组合证明], [have], [声明中间定理], [let], [引入局部定义]
)

= 函数式与逻辑编程 <section>

#[#strong[第二部分]]
