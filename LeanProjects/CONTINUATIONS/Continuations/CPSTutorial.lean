/-
# Continuation Passing Style in a Typed Language — a Lean tutorial

This file is self-contained: it needs nothing beyond Lean core.

A *continuation* is "the rest of the computation": a function that says what to
do with a value once it has been computed. A function written in
**Continuation Passing Style (CPS)** never returns its result directly; instead
it takes an extra argument `k` and *passes* the result to it.

    direct style :  f : A → B
    CPS          :  f_k : A → (B → R) → R

`R` is the **answer type**: the type of whatever the whole program finally
produces. Keeping track of `R` is what makes CPS interesting in a typed
language, and it is a recurring theme below.

Roadmap

  1. First steps: factorial in CPS, and the correctness theorem.
  2. Non-linear recursion: Fibonacci and trees; CPS fixes evaluation order.
  3. Escaping: a continuation can be *ignored*, giving early exit for free.
  4. Higher-order functions: `map` in CPS, with and without a CPS argument.
  5. Defunctionalization: continuations as data, and a typing pitfall.
  6. The continuation monad `Cont r α`, with proofs.
  7. Early exit in the monad.
  8. `callCC`: capturing the current continuation.
  9. Summary.
-/

namespace CPSTutorial

/-! ---------------------------------------------------------------------------
## 1. First steps: factorial
--------------------------------------------------------------------------- -/
namespace Basic

/-- Direct style. The multiplication `n * _` happens *after* the recursive call
returns, so the work that remains is kept implicitly on the call stack. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- CPS. The pending work `n * _` is no longer on the stack: it is packaged into
a new continuation `fun v => k ((n + 1) * v)`. Every call is a tail call. -/
def fact_k : Nat → (Nat → Nat) → Nat
  | 0, k => k 1
  | n + 1, k => fact_k n (fun v => k ((n + 1) * v))

/-- To run a CPS function we supply the *initial* (top-level) continuation.
The identity says "when you have the answer, just return it". -/
def topK : Nat → Nat := fun v => v

#eval fact 7            -- 5040
#eval fact_k 7 topK     -- 5040
#eval fact_k 7 (· + 1)  -- 5041 : the continuation post-processes the result

/-!
Unfolding `fact_k 3 topK` shows the continuation growing while the stack does
not:

    fact_k 3 k₀
  = fact_k 2 (fun v => k₀ (3 * v))
  = fact_k 1 (fun v => k₀ (3 * (2 * v)))
  = fact_k 0 (fun v => k₀ (3 * (2 * (1 * v))))
  = k₀ (3 * (2 * (1 * 1)))

### Correctness

The statement `fact_k n topK = fact n` is too weak to prove by induction: the
recursive call uses a *different* continuation. The standard trick is to
generalize over the continuation — the CPS function equals "compute directly,
then apply `k`".
-/
theorem fact_k_spec (n : Nat) (k : Nat → Nat) : fact_k n k = k (fact n) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp only [fact_k, fact, ih]

theorem fact_k_correct (n : Nat) : fact_k n topK = fact n :=
  fact_k_spec n topK

end Basic

/-! ---------------------------------------------------------------------------
## 2. Non-linear recursion: Fibonacci and trees
--------------------------------------------------------------------------- -/
namespace Basic

/-!
When a function makes *two* recursive calls, CPS forces us to choose which one
runs first; the second call is placed inside the continuation of the first.
Evaluation order, implicit in direct style, becomes explicit in CPS.
-/

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

/-- Compute `fib (n+1)` first, call it `v`; then compute `fib n`, call it `w`;
then hand `w + v` to the original continuation. -/
def fib_k : Nat → (Nat → Nat) → Nat
  | 0, k => k 0
  | 1, k => k 1
  | n + 2, k => fib_k (n + 1) (fun v => fib_k n (fun w => k (w + v)))

#eval fib 10
#guard fib_k 7 id = fib 7
#guard fib_k 10 id = fib 10

theorem fib_k_spec (n : Nat) (k : Nat → Nat) : fib_k n k = k (fib n) := by
  induction n using fib.induct generalizing k with
  | case1 => rfl
  | case2 => rfl
  | case3 n ih₁ ih₂ => simp only [fib_k, fib, ih₁, ih₂]

/-! ### Binary trees -/

inductive Tree where
  | branch : Nat → Tree → Tree → Tree
  | leaf : Nat → Tree
  deriving Repr

/-- Sum of the values stored at the leaves (branch labels are ignored). -/
def Tree.leafsum : Tree → Nat
  | .leaf n => n
  | .branch _ tl tr => tl.leafsum + tr.leafsum

/-- CPS version: left subtree first, then the right one. -/
def Tree.leafsum_k : Tree → (Nat → Nat) → Nat
  | .leaf n, k => k n
  | .branch _ tl tr, k => tl.leafsum_k (fun w => tr.leafsum_k (fun v => k (w + v)))

namespace Examples
def ex1 : Tree := .leaf 5
def ex2 : Tree := .branch 1 (.leaf 3) (.leaf 7)
def ex3 : Tree :=
  .branch 0
    (.leaf 1)
    (.branch 0
      (.leaf 2)
      (.branch 0 (.leaf 3) (.leaf 4)))

#eval ex3.leafsum        -- 10
#eval ex3.leafsum_k id   -- 10
end Examples

theorem Tree.leafsum_k_spec (t : Tree) (k : Nat → Nat) :
    t.leafsum_k k = k t.leafsum := by
  induction t generalizing k with
  | leaf n => rfl
  | branch _ tl tr ihl ihr => simp only [leafsum_k, leafsum, ihl, ihr]

/-! ---------------------------------------------------------------------------
## 3. Escaping: ignoring the continuation
--------------------------------------------------------------------------- -/

/-!
A CPS function is *not obliged* to call its continuation. If it returns
something else instead, the whole "rest of the computation" is discarded:
that is an exception / early exit, with no special language support.

Here, finding a leaf equal to `4` aborts the entire sum with the answer `1000`.
This is possible only because the answer type is fixed to `Nat`, so `1000` is a
legitimate final answer. (Keep this in mind for Section 7.)
-/
def Tree.not4sum_k : Tree → (Nat → Nat) → Nat
  | .leaf n, k => if n ≠ 4 then k n else 1000
  | .branch _ tl tr, k => tl.not4sum_k (fun w => tr.not4sum_k (fun v => k (w + v)))

#eval Examples.ex3.not4sum_k id   -- 1000 : the leaf 4 aborts everything
#eval Examples.ex2.not4sum_k id   -- 10   : no 4, ordinary sum

/-! ---------------------------------------------------------------------------
## 4. Higher-order functions
--------------------------------------------------------------------------- -/

/-!
So far the CPS functions took only first-order data. Higher-order functions
such as `map` raise a new question: the function argument `f` is itself a
computation, so does *it* need to be in CPS too?

We look at both answers:
* `Map_k` keeps `f` in direct style and only CPS-converts the traversal;
* `Map_kk` also expects `f` in CPS, which is what a *full* CPS transformation
  of a program produces.

From here on the answer type is a variable `ρ` rather than a fixed type: a
CPS function that always calls its continuation does not care what the final
answer is.
-/

/-- Direct style: `f a :: _` is pending work waiting for the recursive call. -/
def Map {α β : Type} (f : α → β) : List α → List β
  | [] => []
  | a :: as => f a :: Map f as

/-- CPS traversal, direct-style `f`. The pending work `f a :: _` goes into the
continuation, exactly like `(n + 1) * _` in `fact_k`. -/
def Map_k {α β ρ : Type} (f : α → β) : List α → (List β → ρ) → ρ
  | [], k => k []
  | a :: as, k => Map_k f as (fun v => k (f a :: v))

#eval Map (fun x => x * x) [2, 7, 3]                        -- [4, 49, 9]
#eval Map_k (fun x => x * x) [2, 7, 3] id                   -- [4, 49, 9]
#eval Map_k (fun x => x * x) [2, 7, 3] (fun v => v ++ v)    -- [4, 49, 9, 4, 49, 9]
#eval Map_k (fun x => x * x) [2, 7, 3] List.length          -- 3 : ρ := Nat

/-!
Note the evaluation order: `Map_k` walks to the end of the list first, and the
applications `f a` happen as the continuation unwinds, i.e. *after* the
traversal. With a pure `f` this is invisible; once `f` can have effects (such
as escaping, Section 8) the order matters.
-/

theorem Map_k_spec {α β ρ : Type} (f : α → β) (l : List α) (k : List β → ρ) :
    Map_k f l k = k (Map f l) := by
  induction l generalizing k with
  | nil => rfl
  | cons a as ih => simp only [Map_k, Map, ih]

theorem Map_k_correct {α β : Type} (f : α → β) (l : List α) : Map_k f l id = Map f l :=
  Map_k_spec f l id

/-!
### Fully CPS: the function argument is in CPS too

Now `f_k : α → (β → ρ) → ρ`. We must decide *when* to call it; here we call
`f_k a` first and recurse inside its continuation, so the elements are
processed left to right.
-/
def Map_kk {α β ρ : Type} (f_k : α → (β → ρ) → ρ) : List α → (List β → ρ) → ρ
  | [], k => k []
  | a :: as, k => f_k a (fun b => Map_kk f_k as (fun bs => k (b :: bs)))

/-- `square_k` is the CPS version of `fun x => x * x`. -/
def square_k {ρ : Type} (x : Nat) (k : Nat → ρ) : ρ := k (x * x)

#eval Map_kk square_k [2, 7, 3] id                            -- [4, 49, 9]

/-!
**A typing trap.** It is tempting to write `Map_kk fact_k [1, 2, 3] id`,
since `fact_k` from Section 1 is already in CPS. Lean rejects it:

    #eval Map_kk fact_k [1, 2, 3] id
    -- error: `id` expected to have type `List Nat → Nat`

`fact_k : Nat → (Nat → Nat) → Nat` fixes the answer type to `Nat`, so
`Map_kk` is forced to use `ρ := Nat`, and then the final continuation would
have to turn a `List Nat` into a `Nat`. A CPS function meant to be used as an
argument should be *polymorphic in its answer type*:
-/
def fact_kρ {ρ : Type} : Nat → (Nat → ρ) → ρ
  | 0, k => k 1
  | n + 1, k => fact_kρ n (fun v => k ((n + 1) * v))

theorem fact_kρ_spec {ρ : Type} (n : Nat) (k : Nat → ρ) : fact_kρ n k = k (fact n) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp only [fact_kρ, fact, ih]

#eval Map_kk fact_kρ [1, 2, 3, 4, 5] id                       -- [1, 2, 6, 24, 120]

/-- Correctness needs a hypothesis about the argument: `f_k` must behave like
some direct-style `f`. This is the same "spec" shape as `fact_k_spec`. -/
theorem Map_kk_spec {α β ρ : Type} (f : α → β) (f_k : α → (β → ρ) → ρ)
    (hf : ∀ a k, f_k a k = k (f a)) (l : List α) (k : List β → ρ) :
    Map_kk f_k l k = k (Map f l) := by
  induction l generalizing k with
  | nil => rfl
  | cons a as ih => simp only [Map_kk, Map, hf, ih]

example : Map_kk fact_kρ [1, 2, 3] id = Map fact [1, 2, 3] :=
  Map_kk_spec fact fact_kρ fact_kρ_spec _ id

/-!
### Exercise: `foldLeft`

`foldLeft` is already tail recursive, so there is no pending work for a
continuation to capture: CPS-converting the *traversal* alone just passes `k`
along unchanged. It gets interesting when `fn` is in CPS as well.

1. Write `foldLeft_k (fn : α → β → α) (init : α) : List β → (α → ρ) → ρ`
   and prove `foldLeft_k fn init l k = k (foldLeft fn init l)`.
2. Write `foldLeft_kk` taking `fn_k : α → β → (α → ρ) → ρ`, and prove the
   analogue of `Map_kk_spec`.
-/
def foldLeft {α β : Type} (fn : α → β → α) (init : α) : List β → α
  | [] => init
  | b :: tl => foldLeft fn (fn init b) tl

#eval foldLeft (fun acc x => acc * 10 + x) 0 [1, 2, 3]   -- 123

end Basic

/-! ---------------------------------------------------------------------------
## 5. Defunctionalization: continuations as data
--------------------------------------------------------------------------- -/
namespace Defunc

/-!
Continuations so far are Lean functions (closures). We can instead represent
them as an *inductive datatype* of "stack frames" and interpret them with an
`apply_k` function. This is how CPS is used in compilers and abstract
machines: the datatype *is* an explicit stack.

A first, simple version stores each frame as a closure `α → α`.
-/
inductive Cont (α : Type) : Type where
  | topK : Cont α                        -- empty stack
  | cloK : (α → α) → Cont α → Cont α     -- one frame on top of the rest

def apply_k {α : Type} : Cont α → α → α
  | .topK, v => v
  | .cloK f k, v => apply_k k (f v)

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def fact_k : Nat → Cont Nat → Nat
  | 0, k => apply_k k 1
  | n + 1, k => fact_k n (.cloK (fun v => (n + 1) * v) k)

#eval fact_k 7 .topK   -- 5040

theorem fact_k_spec (n : Nat) (k : Cont Nat) : fact_k n k = apply_k k (fact n) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp only [fact_k, fact, ih, apply_k]

theorem fact_k_correct (n : Nat) : fact_k n .topK = fact n :=
  fact_k_spec n .topK

/-!
### A typing pitfall

`Cont α` only holds frames of type `α → α`, so it is enough for factorial but
not for Fibonacci: the frame "still have to compute `fib n`, then add" needs to
*run another CPS computation*. A tempting fix is to store a closure that itself
receives a continuation:

    inductive Cont : Type → Type → Type where
      | topK : Cont ρ ρ
      | cloK : (α → Cont ρ β → β) → Cont ρ β → Cont ρ α   -- rejected!

Lean rejects this: `Cont` occurs to the *left* of an arrow inside its own
constructor (a non-strictly-positive occurrence), which would make the logic
inconsistent. (It would also live in `Type 1`, because of the quantified `α`.)

The fix is to defunctionalize *properly*: store the **data** a frame needs,
not a closure. Each `fun` in `Basic.fib_k` becomes one constructor whose
arguments are that `fun`'s free variables.
-/
inductive FibFrame where
  | done : FibFrame                          -- `k₀`
  | fibThen : Nat → FibFrame → FibFrame      -- `fun v => fib_k n (fun w => k (w + v))`
  | addTo : Nat → FibFrame → FibFrame        -- `fun w => k (w + v)`

/-!
`fib_k` and `apply_k` are now mutually recursive first-order functions: a tiny
abstract machine. Termination is no longer structural (`apply_k` calls `fib_k`
on a number stored inside the frame), so we mark them `partial` and test
rather than prove.
-/
mutual
partial def fib_k : Nat → FibFrame → Nat
  | 0, k => applyFib k 0
  | 1, k => applyFib k 1
  | n + 2, k => fib_k (n + 1) (.fibThen n k)

partial def applyFib : FibFrame → Nat → Nat
  | .done, v => v
  | .fibThen n k, v => fib_k n (.addTo v k)
  | .addTo v k, w => applyFib k (w + v)
end

#guard fib_k 10 .done = Basic.fib 10
#guard fib_k 15 .done = Basic.fib 15

end Defunc

/-! ---------------------------------------------------------------------------
## 6. The continuation monad
--------------------------------------------------------------------------- -/

/-!
Writing `fun v => ...` by hand gets tedious. Notice that every CPS function
has a type of the shape `(α → r) → r`. Give it a name:
-/

/-- A computation that, given a continuation expecting an `α`, produces the
final answer of type `r`. -/
def Cont (r α : Type) : Type := (α → r) → r

def Cont.run {r α : Type} (c : Cont r α) (k : α → r) : r := c k

/-!
`Cont r` is a monad:
* `pure x` immediately passes `x` to the continuation;
* `c >>= f` runs `c` with a continuation that feeds its result to `f`, then
  continues with the original `k`.

So `do`-notation writes the continuations for us: each `let x ← e` line
means "run `e`, and the remaining lines are its continuation".
-/
instance {r : Type} : Monad (Cont r) where
  pure x := fun k => k x
  bind c f := fun k => c (fun x => f x k)

/-!
Aside, for the logically inclined: with `r := False`, `Cont False α` is
`(α → False) → False`, i.e. `¬¬α`. The continuation monad is the computational
content of the double-negation translation of classical into intuitionistic
logic.
-/

namespace Monadic

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Compare with `Basic.fact_k`: the same function, but the continuation
`fun v => k ((n+1) * v)` is now hidden by `do`. -/
def fact_k {r : Type} : Nat → Cont r Nat
  | 0 => pure 1
  | n + 1 => do
      let v ← fact_k n
      pure ((n + 1) * v)

#eval (fact_k 5).run id          -- 120
#eval (fact_k 5).run (2 * ·)     -- 240

/-- Note the answer type `r` is *arbitrary* here: `fact_k` cannot know what
the final answer will be, so it can only ever hand its result to `k`. -/
theorem fact_k_spec {r : Type} (n : Nat) (k : Nat → r) :
    (fact_k n).run k = k (fact n) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    simp only [Cont.run] at ih ⊢
    simp only [fact_k, bind, pure, ih, fact]

theorem fact_k_correct (n : Nat) : (fact_k n).run id = fact n :=
  fact_k_spec n id

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

def fib_k {r : Type} : Nat → Cont r Nat
  | 0 => pure 0
  | 1 => pure 1
  | n + 2 => do
      let a ← fib_k n
      let b ← fib_k (n + 1)
      pure (a + b)

#guard (fib_k 10).run id = fib 10

theorem fib_k_spec {r : Type} (n : Nat) (k : Nat → r) :
    (fib_k n).run k = k (fib n) := by
  induction n using fib.induct generalizing k with
  | case1 => rfl
  | case2 => rfl
  | case3 n ih₁ ih₂ =>
    simp only [Cont.run] at ih₁ ih₂ ⊢
    simp only [fib_k, bind, pure, ih₁, ih₂, fib]

inductive Tree where
  | branch : Nat → Tree → Tree → Tree
  | leaf : Nat → Tree
  deriving Repr

def Tree.leafsum : Tree → Nat
  | .leaf n => n
  | .branch _ tl tr => tl.leafsum + tr.leafsum

def Tree.leafsum_k {r : Type} : Tree → Cont r Nat
  | .leaf n => pure n
  | .branch _ tl tr => do
      let ll ← tl.leafsum_k
      let lr ← tr.leafsum_k
      pure (ll + lr)

def ex3 : Tree :=
  .branch 0
    (.leaf 1)
    (.branch 0
      (.leaf 2)
      (.branch 0 (.leaf 3) (.leaf 4)))

#eval ex3.leafsum_k.run id   -- 10

theorem Tree.leafsum_k_spec {r : Type} (t : Tree) (k : Nat → r) :
    t.leafsum_k.run k = k t.leafsum := by
  induction t generalizing k with
  | leaf n => rfl
  | branch _ tl tr ihl ihr =>
    simp only [Cont.run] at ihl ihr ⊢
    simp only [leafsum_k, bind, pure, ihl, ihr, leafsum]

/-! ### Higher-order functions in the monad

The two variants of Section 4 reappear. A direct-style `f` becomes `pure (f a)`;
a CPS argument `f_k : α → (β → ρ) → ρ` is exactly a monadic function
`α → Cont r β`. Compare `map_k` with `Basic.Map_kk`: the `do` block is the same
code with the continuations hidden.
-/

def map {α β : Type} (f : α → β) : List α → List β
  | [] => []
  | a :: as => f a :: map f as

/-- `f` is a monadic (= CPS) function. Elements are processed left to right. -/
def map_k {r α β : Type} (f : α → Cont r β) : List α → Cont r (List β)
  | [] => pure []
  | a :: as => do
      let b ← f a
      let bs ← map_k f as
      pure (b :: bs)

#eval (map_k (fun x => pure (x * x)) [2, 7, 3]).run id   -- [4, 49, 9]
#eval (map_k fact_k [1, 2, 3, 4, 5]).run id             -- [1, 2, 6, 24, 120]

/-- As in `Basic.Map_kk_spec`, we assume `f_k` behaves like a direct `f`. -/
theorem map_k_spec {r α β : Type} (f : α → β) (f_k : α → Cont r β)
    (hf : ∀ a (k : β → r), (f_k a).run k = k (f a)) (l : List α) (k : List β → r) :
    (map_k f_k l).run k = k (map f l) := by
  simp only [Cont.run] at hf ⊢
  induction l generalizing k with
  | nil => rfl
  | cons a as ih => simp only [map_k, bind, pure, hf, ih, map]

theorem map_k_fact (l : List Nat) : (map_k fact_k l).run id = map fact l :=
  map_k_spec fact fact_k (fact_k_spec · ·) l id

/-!
**Exercise.** Write `foldLeft_k {r α β : Type} (fn : α → β → Cont r α) (init : α) :
List β → Cont r α` and prove it agrees with `Basic.foldLeft` when `fn` behaves
like a direct-style function (mirror `map_k_spec`).
-/

/-! ---------------------------------------------------------------------------
## 7. Early exit in the monad
--------------------------------------------------------------------------- -/

/-!
To abort with `1000` we must *know* that `1000` is a valid final answer, so
the answer type can no longer be polymorphic: we fix `r := Nat`. Then a
computation of type `Cont Nat Nat` may simply ignore its continuation.

This is the typed lesson of CPS: the power to escape is visible in the type.
A function polymorphic in `r` (like `fact_k` above) provably cannot escape —
that is exactly what `fact_k_spec` says.
-/
def Tree.not4sum_k : Tree → Cont Nat Nat
  | .leaf n =>
      if n ≠ 4 then pure n
      else fun _ => 1000          -- drop the continuation on the floor
  | .branch _ tl tr => do
      let ll ← tl.not4sum_k
      let lr ← tr.not4sum_k
      pure (ll + lr)

#eval ex3.not4sum_k.run id         -- 1000
#eval (Tree.leaf 4).not4sum_k.run id   -- 1000
#eval (Tree.branch 0 (.leaf 1) (.leaf 2)).not4sum_k.run id   -- 3

def Tree.hasLeaf : Tree → Nat → Prop
  | .leaf n, m => m = n
  | .branch _ tl tr, m => tl.hasLeaf m ∨ tr.hasLeaf m

/-- If the final continuation already returns `1000`, so does everything. -/
theorem Tree.not4sum_k_const (t : Tree) : t.not4sum_k (fun _ => 1000) = 1000 := by
  induction t with
  | leaf n => by_cases hn : n = 4 <;> simp [not4sum_k, hn, pure]
  | branch _ tl tr ihl ihr => simp [not4sum_k, bind, pure, ihl, ihr]

/-- The escape really happens: any tree containing a `4` yields `1000`,
*whatever* continuation we start with. -/
theorem Tree.not4sum_k_of_hasLeaf4 (t : Tree) (k : Nat → Nat) (h : t.hasLeaf 4) :
    t.not4sum_k.run k = 1000 := by
  simp only [Cont.run]
  induction t generalizing k with
  | leaf n =>
    cases h
    simp [not4sum_k]
  | branch _ tl tr ihl ihr =>
    rcases h with h | h
    · simp only [not4sum_k, bind]
      exact ihl _ h
    · simp only [not4sum_k, bind, pure]
      simp only [ihr _ h]
      exact not4sum_k_const tl

end Monadic

/-! ---------------------------------------------------------------------------
## 8. `callCC`: call with current continuation
--------------------------------------------------------------------------- -/

/-!
Escaping by writing `fun _ => 1000` by hand breaks the monadic abstraction.
`callCC` packages the pattern: it hands its argument an `exit` function which,
when called with `x`, *jumps* to the continuation that was current when
`callCC` was entered — skipping everything in between.

    callCC : ((α → Cont r β) → Cont r α) → Cont r α

`exit x : Cont r β` ignores its own continuation (of type `β → r`) and resumes
with `k x` instead. Because it never returns, `β` can be anything.

Under `r := False` this type reads `((α → ¬¬β) → ¬¬α) → ¬¬α`: Peirce's law,
in double-negated form. `callCC` is the classical control operator.
-/
def callCC {r α β : Type} (f : (α → Cont r β) → Cont r α) : Cont r α :=
  fun k => f (fun x => fun _ => k x) k

namespace CallCCExamples

/-- `exit` is never used: behaves like `pure 5`. -/
def ex1 {r : Type} : Cont r Nat := callCC (β := Unit) fun _exit => pure 5
#eval ex1.run (· + 1)      -- 6

/-- `exit 10` jumps out; `pure (x + 1000)` is never reached. -/
def ex2 {r : Type} : Cont r Nat := callCC (β := Nat) fun exit => do
  let x ← exit 10
  pure (x + 1000)
#eval ex2.run (· + 1)      -- 11

/-- Code *after* the `callCC` block still runs: `exit` returns to the point
where `callCC` was called, not to the top level. -/
def ex3 {r : Type} : Cont r Nat := do
  let v ← callCC (β := Nat) fun exit => do
    let _ ← exit 10
    pure 999
  pure (v * 2)
#eval ex3.run id           -- 20

def safeDiv {r : Type} (a b : Nat) : Cont r Nat := callCC (β := Unit) fun exit => do
  if b = 0 then exit 0
  pure (a / b)
#eval (safeDiv 10 2).run id    -- 5
#eval (safeDiv 10 0).run id    -- 0

/-- Product of a list that stops at the first `0` without multiplying through
the rest of the list. -/
def prodAux {r : Type} (exit : Nat → Cont r Nat) : List Nat → Cont r Nat
  | [] => pure 1
  | 0 :: _ => exit 0
  | x :: xs => do
      let p ← prodAux exit xs
      pure (x * p)

def prod {r : Type} (xs : List Nat) : Cont r Nat := callCC fun exit => prodAux exit xs
#eval (prod [2, 3, 4]).run id  -- 24
#eval (prod [2, 0, 4]).run id  -- 0

/-- Note `prod` is polymorphic in `r`: unlike `not4sum_k`, the escape target is
the continuation captured by `callCC`, so no particular answer type is needed. -/
theorem prod_zero {r : Type} (xs : List Nat) (k : Nat → r) :
    (prod (0 :: xs)).run k = k 0 := rfl

/-- `not4sum` rewritten with `callCC`: the tree is summed with the escape
continuation threaded through. -/
def not4sumAux {r : Type} (exit : Nat → Cont r Nat) : Monadic.Tree → Cont r Nat
  | .leaf n => if n = 4 then exit 1000 else pure n
  | .branch _ tl tr => do
      let a ← not4sumAux exit tl
      let b ← not4sumAux exit tr
      pure (a + b)

def not4sum {r : Type} (t : Monadic.Tree) : Cont r Nat := callCC fun exit => not4sumAux exit t
#eval (not4sum Monadic.ex3).run id   -- 1000

/-! ### `callCC` with `map`

Because `Monadic.map_k` takes a *monadic* function, that function may use an
escape continuation captured outside the `map`. Here we divide `n` by every
element of a list, but give up with `none` as soon as we meet a `0`: the
elements after the `0` are never visited and no partial list is built.

The `exit` continuation expects an `Option (List Nat)` — the result type of
the whole `callCC` block — while inside `map_k` we are producing `Nat`s.
That is why `exit` has the polymorphic return type `Cont r β`: here `β := Nat`.
-/
def divAll {r : Type} (n : Nat) (xs : List Nat) : Cont r (Option (List Nat)) :=
  callCC (β := Nat) fun exit => do
    let ys ← Monadic.map_k (fun x => if x = 0 then exit none else pure (n / x)) xs
    pure (some ys)

#eval (divAll 100 [1, 2, 5]).run id    -- some [100, 50, 20]
#eval (divAll 100 [1, 0, 5]).run id    -- none

/-- The escape is visible in a proof: a leading `0` yields `none` regardless
of the rest of the list, and regardless of the answer type. -/
theorem divAll_zero {r : Type} (n : Nat) (xs : List Nat) (k : Option (List Nat) → r) :
    (divAll n (0 :: xs)).run k = k none := rfl

/-!
**Exercise.** Using `callCC` and your monadic `foldLeft_k`, write
`prodFold : List Nat → Cont r Nat` that multiplies the elements left to right
and exits with `0` at the first `0`. Prove `(prodFold (0 :: xs)).run k = k 0`.
-/

end CallCCExamples

/-! ---------------------------------------------------------------------------
## 9. Summary
--------------------------------------------------------------------------- -/

/-!
* A CPS function takes an extra argument `k`, the continuation, and passes its
  result to `k` instead of returning it. All calls become tail calls.
* CPS makes evaluation order explicit (Section 2).
* Correctness proofs generalize over the continuation:
  `f_k x k = k (f x)`.
* A function that does not call `k` aborts the rest of the computation
  (Section 3). In a typed setting this requires a concrete answer type `r`;
  code polymorphic in `r` cannot escape (Sections 6–7).
* For higher-order functions, one can CPS-convert only the traversal, or also
  require the function argument in CPS; the latter is what lets an argument
  escape, e.g. via `callCC` inside `map` (Sections 4, 6, 8).
* Continuations can be represented as first-order data (defunctionalization),
  provided frames store data rather than closures over continuations —
  otherwise the datatype is not strictly positive (Section 5).
* `Cont r α := (α → r) → r` is a monad; `do`-notation writes the continuations
  for you, and `callCC` exposes the current continuation as a first-class
  escape function (Sections 6, 8).

Exercises
1. Write `Basic.Tree.leafsum_k` so that it visits the *right* subtree first.
   Does the correctness proof change?
2. Prove `Basic.Tree.not4sum_k t k = 1000` whenever `t` has a leaf `4`.
3. Prove `(CallCCExamples.not4sum t).run k = k 1000` when `t.hasLeaf 4`.
4. Give `Defunc.fib_k` a termination measure and drop `partial`.
5. `foldLeft` in CPS: `Basic.foldLeft_k` and `Basic.foldLeft_kk` (Section 4),
   the monadic `Monadic.foldLeft_k` (Section 6), and `prodFold` with `callCC`
   (Section 8).
-/

end CPSTutorial
