// Continue-continuations.typ
// Compile with:  typst compile Continue-continuations.typ

#set document(
  title: "Continuations in Continue.lean",
  author: "Notes on Continue.lean",
)

#set page(
  paper: "a4",
  margin: (x: 2.2cm, y: 2.4cm),
  numbering: "1 / 1",
  number-align: center,
)

#set text(font: "Libertinus Serif", size: 10.5pt, lang: "en")
#set par(justify: true, leading: 0.62em)

#show heading: set block(above: 1.4em, below: 0.8em)
#show heading.where(level: 1): set text(size: 16pt)
#show heading.where(level: 2): set text(size: 12.5pt)
#show heading.where(level: 3): set text(size: 11pt, style: "italic")

#set heading(numbering: "1.1")

// ---- code styling -----------------------------------------------------------

#let codebg = rgb("#f4f4f2")
#let rulec = rgb("#d8d8d4")

#show raw: set text(font: "DejaVu Sans Mono", size: 8.6pt)

#show raw.where(block: true): it => block(
  fill: codebg,
  stroke: (left: 2pt + rgb("#9a9a94")),
  inset: (x: 9pt, y: 8pt),
  radius: 2pt,
  width: 100%,
  breakable: true,
  it,
)

#show raw.where(block: false): it => box(
  fill: codebg,
  inset: (x: 2.5pt),
  outset: (y: 2.5pt),
  radius: 2pt,
  it,
)

#set terms(separator: [: ], hanging-indent: 1.1em)
#show terms: it => { set par(justify: false); it }
#show table: it => { set par(justify: false); it }

// ---- small helpers ----------------------------------------------------------

#let note(title, body) = block(
  fill: rgb("#eef2f7"),
  stroke: (left: 2pt + rgb("#5b7fa6")),
  inset: (x: 10pt, y: 9pt),
  radius: 2pt,
  width: 100%,
  breakable: true,
  [*#title.* #body],
)

#let claim(title, body) = block(
  stroke: 0.6pt + rgb("#9a9a94"),
  inset: (x: 10pt, y: 9pt),
  radius: 2pt,
  width: 100%,
  breakable: false,
  [*#title.* #body],
)

#let tbl(..args) = table(
  stroke: (x, y) => (
    top: if y == 1 { 0.6pt + rulec } else { 0pt },
    bottom: 0pt, left: 0pt, right: 0pt,
  ),
  inset: (x: 6pt, y: 5pt),
  align: left + top,
  ..args,
)

// ---- math names -------------------------------------------------------------

#let fact = math.op("fact")
#let factk = $fact_k$
#let fib = math.op("fib")
#let fibk = $fib_k$
#let pure = math.op("pure")
#let bind = math.op("bind")
#let id = math.op("id")
#let apply = math.op("apply")
#let bfact = math.op("better_fact")
#let qed = [#h(1fr) $square$]

// =============================================================================

#align(center)[
  #text(size: 20pt, weight: "bold")[Continuations in `Continue.lean`]

  #v(0.3em)
  #text(size: 11pt)[What they are, three ways to formalise them, and why the CPS programs are correct]

  #v(0.6em)
  #text(size: 9.5pt, fill: luma(90))[
    Lean 4.33.1 · core Lean only, no Mathlib · every theorem below is checked, no `sorry`
  ]
]

#v(1.2em)
#line(length: 100%, stroke: 0.6pt + rulec)
#v(0.6em)

#outline(depth: 2, indent: 1.2em)

#v(0.6em)
#line(length: 100%, stroke: 0.6pt + rulec)

= What a continuation is

Take the ordinary factorial:

```lean
def fact : Nat → Nat :=
    fun n => match n with
    |   0 => 1
    |   m + 1 => n * fact m
```

The recursive call `fact m` is _not_ the last thing that happens in its branch.
After it returns, somebody still has to multiply the result by `n`. That pending
work --- "take the value I am about to produce and multiply it by `n`, then hand it
to whoever was waiting for _me_" --- is the *continuation* of the call. In a normal
implementation it is invisible: it lives in the stack frame and the return address.

*Continuation-passing style* (CPS) makes it visible. Every function takes one extra
argument $k$, a function that says what to do with the result, and instead of
_returning_ a value $v$ it _calls_ $k$ on $v$:

$ "direct:" quad f : A -> B wide wide "CPS:" quad f_k : A -> (B -> R) -> R $

$R$ is the *answer type*: the type of the final result of the whole program. A CPS
function never learns what $R$ is used for; it only promises to feed a $B$ to its
continuation.

Two consequences follow, and they are the reason anyone bothers:

- *Every call is a tail call.* Nothing is left to do after a call returns, because
  the "afterwards" was packaged into $k$ and passed along. The stack is replaced by
  a chain of closures on the heap.
- *Control becomes data.* Since "the rest of the computation" is a value, a
  function can ignore it, call it twice, or stash it. That is what `callCC`
  exposes (@sec-monad).

The specification that ties the two styles together is always the same shape, and
it is the theorem this whole file is about:

#claim[CPS correctness][
  $f_k (n, k) = k (f(n))$ for every continuation $k$. Running a CPS function with
  $k$ is the same as running the direct function and then applying $k$.
]

Instantiating $k$ with the identity gives $f_k (n, id) = f(n)$.

= Three formalisations

`Continue.lean` builds the idea three times, each in its own namespace.

#tbl(
  columns: (auto, auto, 1fr),
  [*Namespace*], [*A continuation is…*], [*Status*],
  [`basic_cont`], [a Lean function `Nat → Nat`], [definitions and `#eval` only],
  [`ADT_Cont`], [a value of an inductive type, run by an interpreter `apply_k`],
  [`equfact` proved],
  [`GADT_Cont`], [an inductive type indexed by argument and answer type],
  [abandoned, rejected by the kernel],
  [`MonadicCont`], [a computation `(α → r) → r`, with a `Monad` instance],
  [`fact_eq_fact` and `fib_eq_fib` proved],
)

== Continuations as functions --- `basic_cont`

```lean
def fact_k (n : Nat) (k : Nat → Nat) : Nat :=
    match n with
    |   0 => k 1
    |   m + 1 => fact_k m (fun v => k (n * v))
def top_k : Nat → Nat := fun v => v
```

The base case does not return `1`, it _passes_ `1` to `k`. The recursive case makes
a tail call, with a bigger continuation: "multiply by `n`, then do what `k` would
have done". `top_k` is the continuation of the whole program --- there is nothing
left to do, so it is the identity. Unfolding `fact_k 3 top_k`:

```
fact_k 3 top_k
= fact_k 2 (fun v => top_k (3 * v))
= fact_k 1 (fun v => top_k (3 * (2 * v)))
= fact_k 0 (fun v => top_k (3 * (2 * (1 * v))))
=          top_k (3 * (2 * (1 * 1)))
= 6
```

The multiplications that `fact` would have left on the stack are accumulated inside
the closure instead.

== Continuations as data --- `ADT_Cont` <sec-adt>

A closure is opaque: you can call it and nothing else. *Defunctionalisation*
replaces it by a first-order data structure plus an interpreter.

```lean
inductive Cont (α : Type) : Type where
|   TopK : Cont α
|   CloK : (α → α) → Cont α → Cont α

def apply_k (k : Cont α) (v  : α) : α :=
    match k with
    |   .TopK => v
    |   .CloK clo saved_k => apply_k saved_k (clo v)

def better_fact (n : Nat) (k : Cont Nat) : Nat :=
    match n with
    |   0 => apply_k k 1
    |   m + 1 => better_fact m (Cont.CloK (fun v => n * v) k)
```

`Cont α` is literally a linked list of pending steps: `TopK` is the empty stack,
and `CloK clo saved_k` is a frame `clo` pushed on top of `saved_k`. `apply_k` is
"return `v`": pop the top frame, run it, and return the result to the frame below.
This is the stack that CPS removed, now rebuilt as an explicit, inspectable value.

The price is that argument and answer types are forced to coincide: each frame is
an `α → α`, so the type cannot express a continuation that takes a `Nat` and
eventually answers with, say, a `String`.

== An indexed attempt --- `GADT_Cont`

The commented-out block tries to lift that restriction with a two-index family
`Cont ρ α` ("expects an `α`, ultimately answers `ρ`") whose frame is itself in CPS:

```lean
|   CloK : (α → (Cont ρ β) → β) → Cont ρ β → Cont ρ …
```

The frame's function type takes a `Cont ρ β` as an _argument_. That puts the type
being defined to the left of an arrow inside its own constructor --- a *negative
occurrence* --- and Lean's kernel refuses such inductive types, because strict
positivity is what keeps recursion over them well-founded (without it one can
encode a term of type `False`). The file notes this (`Negative occurence ... does
not work`) and moves on.

A frame of plain type `α → β` with a tail `Cont ρ β` would be accepted; the
difficulty is specific to wanting frames that are themselves handed a continuation.

== Continuations as a monad --- `MonadicCont` <sec-monad>

The last namespace keeps continuations as functions but hides the plumbing.

```lean
def Cont (r α : Type) : Type := (α → r) → r

def runCont (c : Cont r α) (k : α → r) : r := c k

instance : Monad (Cont r) where
    pure x := fun k => k x
    bind c f := fun k => c (fun x => f x k)
```

A value of `Cont r α` is "a computation that will produce an `α`, once you tell it
what to do with one". Reading the two operations as equations:

$ pure(x)(k) = k(x) wide wide bind(c, f)(k) = c(lambda x. thin f(x)(k)) $

`pure x` hands `x` straight to the continuation. `bind c f` runs `c` with a
continuation that receives `c`'s result `x`, builds the next computation `f x`,
and runs _that_ with the original `k`. All the "extend the continuation" steps
written by hand in `basic_cont` are this one line.

With the instance in place, `do`-notation writes CPS code that looks direct:

```lean
def fact_k (n : Nat) : Cont Nat Nat := match n with
|   0 => pure 1
|   m + 1 => do
        let res ← fact_k m
        pure (n * res)

def fib_k (n : Nat) : Cont Nat Nat := match n with
|   0 => pure 0
|   1 => pure 1
|   n + 2 => do
        let res₁ ← fib_k n
        let res₂ ← fib_k (n + 1)
        pure (res₁ + res₂)
```

Because `Cont Nat Nat` _is_ `(Nat → Nat) → Nat` by definition, `fact_k m foo` is a
well-typed application, and the theorems below state everything in that form.
Desugaring the `do` blocks and unfolding `bind` and `pure` gives the equations the
proofs actually use:

$ factk (m+1)(k) &= factk (m) (lambda v. thin k((m+1) dot v)) \
  fibk (n+2)(k) &= fibk (n) (lambda x. thin fibk (n+1) (lambda y. thin k(x + y))) $
#align(right)[#v(-2.6em) ($star$) #v(1em)]

The first is exactly `basic_cont.fact_k`. The second shows something the direct
`fib` hides: an *evaluation order*. `fib_k n` runs first, and the whole of
`fib_k (n + 1)` sits inside its continuation.

#note[`callCC`][
  ```lean
  def callCC (f : (α → Cont r β) → Cont r α) : Cont r α :=
      fun k => f (fun x => fun _ => k x) k
  ```
  `f` is given an "escape" function. Calling it with `x` yields a computation that
  throws away its own continuation (the `_`) and jumps to the captured `k`. It is
  defined in the file but not used by `fact_k` or `fib_k`, neither of which does
  anything non-local.
]

= Why identity alone is not enough to induct on

All three correctness theorems are stated for the top-level continuation only:

```lean
theorem equfact      : ∀ n, better_fact n .TopK = fact n
theorem fact_eq_fact : ∀ n, fact n = runCont (fact_k n) (fun v => v)
theorem fib_eq_fib   : ∀ n, fib n = runCont (fib_k n) (fun v => v)
```

None of them can be proved by induction as stated. The recursive call in a CPS
function is made with a _different_ continuation from the one it was given, so an
induction hypothesis that only speaks about the identity never matches the goal.
For factorial, the hypothesis says $factk (m)(id) = fact(m)$ while the goal, by
($star$), is about $factk (m)(lambda v. thin (m+1) dot v)$.

The fix is the standard one: strengthen the statement to *all* continuations,
prove that by induction with the continuation universally quantified in the
hypothesis, then specialise. Each proof below is this pattern, differing only in
the shape of the recursion.

= Proof of `fact` correctness

== The defunctionalised version: `helper` and `equfact`

#claim[Lemma `helper`][
  For all $n$ and all $k : "Cont" NN$, #h(0.3em) $bfact(n, k) = apply_k (k, fact(n))$.
]

```lean
theorem helper : better_fact n k = apply_k k (fact n) := by
    induction n generalizing k with
    |   zero => rfl
    |   succ n h =>
            simp [better_fact, fact]
            rw [@h (Cont.CloK (fun v ↦ (n + 1) * v) k)]
            simp only [apply_k]
```

_Proof._ Induction on $n$, with $k$ generalised.

_Base._ $bfact(0, k)$ unfolds to $apply_k (k, 1)$ and $fact(0)$ to $1$; both sides
are the same term, so `rfl`.

_Step._ Assume the claim for $n$ and every continuation. Write
$k' = "CloK"(lambda v. thin (n+1) dot v, thin k)$. Then

$ bfact(n+1, k)
  &= bfact(n, k') && "definition" \
  &= apply_k (k', fact(n)) && "hypothesis at" k' \
  &= apply_k (k, (n+1) dot fact(n)) && "definition of" apply_k "on CloK" \
  &= apply_k (k, fact(n+1)) && "definition of" fact #qed $

`generalizing k` is what makes the second line legal: the hypothesis `h` is
quantified over continuations and is instantiated at $k'$, not at $k$.

`equfact` is then the instance $k = "TopK"$, since $apply_k ("TopK", v) = v$:

```lean
theorem equfact : ∀ n, better_fact n .TopK = fact n := by
    intro n
    fun_induction fact with
    |   case1 => rfl
    |   case2 m ih1 =>
            simp [better_fact]
            apply helper
```

The `fun_induction` here only performs a case split --- `ih1` is never used --- and
the successor case is closed by `helper` at $k = "CloK"(lambda v. thin (m+1) dot v, "TopK")$.

== The monadic version: `fact_and_fact` and `fact_eq_fact`

#claim[Lemma `fact_and_fact`][
  For all $m$ and all $k : NN -> NN$, #h(0.3em) $factk (m)(k) = k(fact(m))$.
]

```lean
theorem fact_and_fact {m : Nat} {foo : Nat → Nat} : (fact_k m foo) = foo (fact m) := by
    induction m generalizing foo with
    |   zero =>
            simp [fact_k, pure, fact]
    |   succ n hn =>
            simp only [fact_k, bind, pure, fact]
            rw [@hn (fun v => foo ((n + 1) * v))]
```

_Proof._ Induction on $m$, with $k$ generalised.

_Base._ $factk (0)(k) = pure(1)(k) = k(1) = k(fact(0))$.

_Step._ Assume the claim for $n$ and every continuation. Then

$ factk (n+1)(k)
  &= factk (n)(lambda v. thin k((n+1) dot v)) && "by" (star) \
  &= (lambda v. thin k((n+1) dot v))(fact(n)) && "hypothesis at" lambda v. thin k((n+1) dot v) \
  &= k((n+1) dot fact(n)) = k(fact(n+1)) #qed $

In the script, `simp only [fact_k, bind, pure, fact]` produces the first line and
unfolds `fact (n + 1)` on the right; the `rw` with the explicitly instantiated
hypothesis does the second; the remaining goal holds by $beta$-reduction, which
`rw` closes with its automatic `rfl`.

#claim[Theorem `fact_eq_fact`][
  For all $n$, #h(0.3em) $fact(n) = "runCont"(factk (n), id)$.
]

```lean
theorem fact_eq_fact : ∀ n, fact n = runCont (fact_k n) (fun v => v) := by
    intro n
    simp [runCont]
    induction n with
    |   zero => rfl
    |   succ m hm =>
            simp only [fact, fact_k, bind, pure]
            rw [← @fact_and_fact m (fun x => (m + 1) * x)]
```

_Proof._ `runCont c k` is `c k` by definition, so the goal is
$fact(n) = factk (n)(id)$, which is the lemma at $k = id$ read right to left. #qed

The script reaches the same place by a slightly longer road: it splits on $n$, and
in the successor case unfolds both sides to
$(m+1) dot fact(m) = factk (m)(lambda x. thin (m+1) dot x)$, then rewrites the left
side _backwards_ with the lemma. The induction hypothesis `hm` is not used; the
`induction` is acting as a case split. `rw [fact_and_fact]` after the `simp` would
do the whole thing.

= Proof of `fib` correctness

== What is different

Two things make Fibonacci harder than factorial.

*Two recursive calls.* $fib(n+2)$ depends on both $fib(n+1)$ and $fib(n)$. Ordinary
induction on $n$ supplies a hypothesis for the immediate predecessor only, so in
the step from $n+1$ to $n+2$ there is nothing to say about $n$. The proof needs an
induction principle with *two* hypotheses.

*Nested continuations.* By ($star$), the continuation handed to $fibk (n)$
contains a call to $fibk (n+1)$. So the two hypotheses must be used in a particular
order, outside in, and each must hold for an arbitrary continuation --- the first
one is applied at a continuation that is not remotely the identity.

Lean generates the right principle from the definition of `fib` itself.
`fun_induction fib m` splits the goal along `fib`'s three equations and, in the
third, provides one hypothesis per recursive call:

#tbl(
  columns: (auto, auto, 1fr),
  [*Case*], [*Instance*], [*Hypotheses*],
  [`case1`], [$m = 0$], [none],
  [`case2`], [$m = 1$], [none],
  [`case3 n ih₁ ih₂`], [$m = n + 2$],
  [`ih₁` for $n+1$, #h(0.3em) `ih₂` for $n$],
)

== The generalised lemma

#claim[Lemma `fib_and_fib`][
  For all $m$ and all $k : NN -> NN$, #h(0.3em) $fibk (m)(k) = k(fib(m))$.
]

```lean
theorem fib_and_fib {m : Nat} : ∀ foo : Nat → Nat, (fib_k m foo) = foo (fib m) := by
    fun_induction fib m with
    |   case1 => intro foo; rfl
    |   case2 => intro foo; rfl
    |   case3 n ih₁ ih₂ =>
            intro foo
            simp only [fib_k, bind, pure]
            rw [ih₂, ih₁, Nat.add_comm]
```

The continuation is quantified _inside_ the statement (`∀ foo`, to the right of the
colon) rather than taken as a parameter. That is what generalises it: the property
being proved by induction is "for every continuation, …", so `ih₁` and `ih₂` come
out as

$ "ih"_1 : forall k, thin fibk (n+1)(k) = k(fib(n+1)) wide
  "ih"_2 : forall k, thin fibk (n)(k) = k(fib(n)) $

_Proof._ By the functional induction principle of $fib$.

_Case $m = 0$._ $fibk (0)(k) = pure(0)(k) = k(0) = k(fib(0))$, by unfolding.

_Case $m = 1$._ $fibk (1)(k) = pure(1)(k) = k(1) = k(fib(1))$, likewise.

_Case $m = n + 2$._ Fix $k$. Then

$ fibk (n+2)(k)
  &= fibk (n)(lambda x. thin fibk (n+1)(lambda y. thin k(x + y))) && "by" (star) \
  &= fibk (n+1)(lambda y. thin k(fib(n) + y)) && "ih"_2 "at the outer continuation" \
  &= k(fib(n) + fib(n+1)) && "ih"_1 "at" lambda y. thin k(fib(n) + y) \
  &= k(fib(n+1) + fib(n)) && "commutativity of" + \
  &= k(fib(n+2)) && "definition of" fib #qed $

Each line is one step of the script. `simp only [fib_k, bind, pure]` is the first.
`rw [ih₂]` rewrites the outermost `fib_k n …`, substituting $fib(n)$ for $x$ in the
body of its continuation. `rw [ih₁]` then does the same for the `fib_k (n + 1) …`
that this exposes. Lean finds the continuation to instantiate each hypothesis at by
unification, so neither needs an explicit argument.

The final `Nat.add_comm` is not cosmetic. `fib_k` binds `fib_k n` first and
`fib_k (n + 1)` second and returns `res₁ + res₂`, that is $fib(n) + fib(n+1)$,
whereas `fib` is defined as `fib (n + 1) + fib n`. The CPS program and its
specification add the same two numbers in opposite orders, and the proof has to
say so. After the swap both sides are `foo (fib (n + 1) + fib n)` and the `rfl`
that `rw` tries automatically closes the goal.

== The theorem

#claim[Theorem `fib_eq_fib`][
  For all $n$, #h(0.3em) $fib(n) = "runCont"(fibk (n), id)$.
]

```lean
theorem fib_eq_fib : ∀ n, fib n = runCont (fib_k n) (fun v => v) := by
    intro n
    simp only [runCont]
    rw [fib_and_fib]
```

_Proof._ Unfolding `runCont` leaves $fib(n) = fibk (n)(lambda v. thin v)$. Rewriting
with the lemma at $k = lambda v. thin v$ turns the right-hand side into
$(lambda v. thin v)(fib(n))$, which is $fib(n)$ by $beta$-reduction. #qed

== Why the direct attempts get stuck

Two natural approaches fail, and it is worth seeing why, since the fix is not
obvious from the error.

- *Inducting on the theorem itself.* The hypothesis speaks only about the identity
  continuation, and after one unfolding the goal is about
  $lambda x. thin fibk (n+1)(lambda y. thin x + y)$. Nothing matches.
- *Generalising the continuation but using plain `induction`.* In the successor
  case the only hypothesis is about $fibk (n+1)$, yet the outermost call in the
  unfolded goal is $fibk (n)$. A nested `induction` or `cases` on $n$ exposes the
  structure but does not bring back a hypothesis for $n$, because the outer
  hypothesis was fixed at $n+1$ before the split.

Strong induction (`Nat.strongRecOn`, which the file `#check`s) would also work,
with the two hypotheses obtained from $n < n + 2$ and $n + 1 < n + 2$.
`fun_induction` gives the same thing with the case analysis already done.

= Summary

#tbl(
  columns: (auto, 1fr, auto),
  [*Theorem*], [*Statement*], [*Induction*],
  [`helper`], [$bfact(n, k) = apply_k (k, fact(n))$], [on $n$, $k$ generalised],
  [`equfact`], [$bfact(n, "TopK") = fact(n)$], [instance of `helper`],
  [`fact_and_fact`], [$factk (m)(k) = k(fact(m))$], [on $m$, $k$ generalised],
  [`fact_eq_fact`], [$fact(n) = factk (n)(id)$], [instance of `fact_and_fact`],
  [`fib_and_fib`], [$fibk (m)(k) = k(fib(m))$], [functional induction on $fib$],
  [`fib_eq_fib`], [$fib(n) = fibk (n)(id)$], [instance of `fib_and_fib`],
)

The pattern is uniform. A CPS function is correct when $f_k (n)(k) = k(f(n))$ for
_every_ $k$; that statement is the one strong enough to be its own induction
hypothesis, and the induction should follow the recursion of the direct function
$f$. The top-level theorem is then a one-line corollary at $k = id$.
