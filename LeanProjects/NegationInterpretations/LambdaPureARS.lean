import LeanProjects.ARS.ARS

/-!
# Pure untyped λ-calculus with βη-reduction, as a `Reduction`

A corrected rewrite of `LambdaPure.lean` (which is left untouched), built on the
`Reduce` API of `LeanProjects/ARS/ARS.lean`.

## What was wrong in `LambdaPure.lean`

* **η was unsound.**  The rule `λ. M 0 ⟶ M` had neither the side condition
  `x ∉ FV(M)` nor the index lowering that removing a binder requires.  It gave
  `λx. x x ⟶ x` (a closed term reducing to a free variable, see `ω_not_eta`),
  and it reduced `λx. y x` to index `1` instead of `0`, which is the wrong
  variable (see `eta_lowers_index`, `not_eta_keeps_index`).  As in `LambdaMu.lean`, the rule is now stated against
  `M.shift 1 0`: those are exactly the bodies in which index `0` does not occur,
  and the reduct is the unshifted `M`.
* `ToString Term` was declared twice.
* The reduction was a bare `Term → Term → Prop`, so none of the arrows or the
  `Rel.*` properties of the ARS library could be used on it.

`shift`, `subst` and `subst0` were already correct; `subst_shift` and
`subst_var_shift` below check the equations that β and η rely on.

## What the ARS layer buys

`Step : Rel Term` is registered as `Reduction Term`, so the file uses
`⟶ ⟶∗ ⟶⁺ ⟷∗ ↓ ↑ ⟶^[n]`, mixed `calc` chains, `ReflTransClo.congr`, and the
properties `Step.NormalForm`, `Step.NormalFormOf`, `Step.SN`, `Step.Deterministic`,
`Step.StronglyNormalizing`, `Step.WeaklyNormalizing`, … by dot notation.
-/

namespace NegationInterpretations
namespace LambdaPure

open Reduce

/-! ## Terms (de Bruijn) -/

inductive Term where
  | var : Nat → Term
  | lam : Term → Term
  | app : Term → Term → Term
  deriving DecidableEq

open Term

/-! ## Pretty printing

Bound variables are named `x0, x1, …` by binder depth; a free index `k` under
`d` binders prints as `free_{k - d}`. -/

namespace Term

private def freshName (n : Nat) : String := s!"x{n}"

private def toStringAux : List String → Nat → Term → String
  | env, _, .var k =>
    match env[k]? with
    | some x => x
    | none   => s!"free_{k - env.length}"
  | env, next, .lam t =>
    let x := freshName next
    s!"(λ{x}. {toStringAux (x :: env) (next + 1) t})"
  | env, next, .app t u =>
    s!"({toStringAux env next t} {toStringAux env next u})"

def toString (t : Term) : String := toStringAux [] 0 t

end Term

instance : ToString Term := ⟨Term.toString⟩

/-! ## Shifting and substitution -/

/-- Shift free indices `≥ c` up by `d`. -/
def Term.shift (d : Nat) : Nat → Term → Term
  | c, .var n   => if n < c then .var n else .var (n + d)
  | c, .lam u   => .lam (Term.shift d (c + 1) u)
  | c, .app t u => .app (Term.shift d c t) (Term.shift d c u)

/-- `subst v n t`: under `n` binders, replace index `n` by `v` (shifted past
those binders) and lower every larger index by one, since the binder of `n`
is being removed. -/
def Term.subst (v : Term) : Nat → Term → Term
  | n, .var k =>
    if k < n then .var k
    else if k = n then Term.shift n 0 v
    else .var (k - 1)
  | n, .lam u   => .lam (Term.subst v (n + 1) u)
  | n, .app t u => .app (Term.subst v n t) (Term.subst v n u)

/-- `subst0 v u` is `u[v/x]`: substitute `v` for the outermost bound variable
of the body `u`. -/
def Term.subst0 (v u : Term) : Term := Term.subst v 0 u

@[simp] theorem Term.shift_zero : ∀ (c : Nat) (t : Term), Term.shift 0 c t = t
  | c, .var n   => by by_cases h : n < c <;> simp [Term.shift, h]
  | c, .lam u   => by simp [Term.shift, Term.shift_zero (c + 1) u]
  | c, .app t u => by simp [Term.shift, Term.shift_zero c t, Term.shift_zero c u]

/-- Substituting into a term that does not mention index `c` only undoes the
shift. This is the equation β needs when the argument is discarded, and η needs
to be sound. -/
@[simp] theorem Term.subst_shift (v : Term) :
    ∀ (c : Nat) (t : Term), Term.subst v c (Term.shift 1 c t) = t
  | c, .var n => by
    by_cases h : n < c
    · simp [Term.shift, Term.subst, h]
    · simp only [Term.shift, Term.subst, if_neg h]
      rw [if_neg (by omega), if_neg (by omega)]
      simp
  | c, .lam u   => by simp [Term.shift, Term.subst, Term.subst_shift v (c + 1) u]
  | c, .app t u => by
    simp [Term.shift, Term.subst, Term.subst_shift v c t, Term.subst_shift v c u]

/-- Replacing index `c` by itself after opening a gap above it is the identity.
This is the equation behind the second βη critical pair. -/
theorem Term.subst_var_shift :
    ∀ (c : Nat) (t : Term), Term.subst (var 0) c (Term.shift 1 (c + 1) t) = t
  | c, .var n => by
    by_cases h₁ : n < c + 1
    · by_cases h₂ : n < c
      · simp [Term.shift, Term.subst, h₁, h₂]
      · have : n = c := by omega
        subst this; simp [Term.shift, Term.subst]
    · simp only [Term.shift, Term.subst, if_neg h₁]
      rw [if_neg (by omega), if_neg (by omega)]
      simp
  | c, .lam u   => by simp [Term.shift, Term.subst, Term.subst_var_shift (c + 1) u]
  | c, .app t u => by
    simp [Term.shift, Term.subst, Term.subst_var_shift c t, Term.subst_var_shift c u]

theorem Term.shift_ne_var (t : Term) (c : Nat) : Term.shift 1 c t ≠ var c := by
  cases t with
  | var n => by_cases h : n < c <;> simp [Term.shift, h] <;> omega
  | lam u => simp [Term.shift]
  | app t u => simp [Term.shift]

/-! ## One-step βη-reduction -/

inductive Step : Rel Term
  /-- `(λx. M) N ⟶ M[N/x]`. -/
  | beta {M N : Term} : Step (app (lam M) N) (Term.subst0 N M)
  /-- `λx. M x ⟶ M` for `x ∉ FV(M)`: the body is `M` shifted past the binder. -/
  | eta {M : Term} : Step (lam (app (Term.shift 1 0 M) (var 0))) M
  | abs {M M' : Term} : Step M M' → Step (lam M) (lam M')
  | applyLeft {M M' N : Term} : Step M M' → Step (app M N) (app M' N)
  | applyRight {M N N' : Term} : Step N N' → Step (app M N) (app M N')

instance : Reduction Term := ⟨Step⟩

open scoped Reduction.Notation

/-- β with the contractum given up to a (usually `rfl`) equation. -/
theorem Step.beta_of_eq {M N P : Term} (h : Term.subst0 N M = P) : app (lam M) N ⟶ P :=
  h ▸ Step.beta

/-- η with the shifted body given up to a (usually `rfl`) equation. Needed because
unification cannot invert `shift`. -/
theorem Step.eta_of_eq {M B : Term} (h : B = Term.shift 1 0 M) : lam (app B (var 0)) ⟶ M :=
  h ▸ Step.eta

/-! ### Inversion -/

theorem Step.var_nf (n : Nat) : Step.NormalForm (var n) := by
  rintro ⟨_, h⟩; cases h

theorem Step.lam_inv {M t : Term} (h : lam M ⟶ t) :
    (∃ M', M ⟶ M' ∧ t = lam M') ∨ M = app (Term.shift 1 0 t) (var 0) := by
  cases h with
  | eta   => exact .inr rfl
  | abs h => exact .inl ⟨_, h, rfl⟩

theorem Step.app_inv {M N t : Term} (h : app M N ⟶ t) :
    (∃ P, M = lam P ∧ t = Term.subst0 N P) ∨
    (∃ M', M ⟶ M' ∧ t = app M' N) ∨
    (∃ N', N ⟶ N' ∧ t = app M N') := by
  cases h with
  | beta         => exact .inl ⟨_, rfl, rfl⟩
  | applyLeft h  => exact .inr (.inl ⟨_, h, rfl⟩)
  | applyRight h => exact .inr (.inr ⟨_, h, rfl⟩)

/-! ## `calc` support for `⟶⁺`

`ARS.lean` provides the `Trans` instances for `⟶∗` only. These do the same for
`⟶⁺`. Each has a closure as one of its first two arguments, so none of them
overlaps with `Trans` instances for unrelated relations. -/

section
variable {A : Type _} {R : Rel A} {a b c : A}

theorem _root_.Reduce.TransClo.head (r : R a b) (h : TransClo R b c) : TransClo R a c :=
  TransClo.trans (.single r) h

theorem _root_.Reduce.TransClo.toReflTransClo (h : TransClo R a b) : ReflTransClo R a b := by
  induction h with
  | lift r      => exact .single r
  | tail _ r ih => exact ih.tail r

theorem _root_.Reduce.TransClo.trans_rtc (h₁ : TransClo R a b) (h₂ : ReflTransClo R b c) :
    TransClo R a c := by
  induction h₂ with
  | refl        => exact h₁
  | tail _ r ih => exact (ih h₁).tail r

theorem _root_.Reduce.TransClo.congr (f : A → A) (hf : ∀ {x y}, R x y → R (f x) (f y))
    (h : TransClo R a b) : TransClo R (f a) (f b) := by
  induction h with
  | lift r      => exact .single (hf r)
  | tail _ r ih => exact ih.tail (hf r)

instance : Trans (TransClo R) R (TransClo R) := ⟨TransClo.tail⟩
instance : Trans R (TransClo R) (TransClo R) := ⟨TransClo.head⟩
instance : Trans (TransClo R) (ReflTransClo R) (TransClo R) := ⟨TransClo.trans_rtc⟩

end

/-! ## Compatibility: `⟶∗`, `⟶⁺` and `⟷∗` are congruences -/

section Congr
variable {M M' N N' : Term}

theorem star_abs (h : M ⟶∗ M') : lam M ⟶∗ lam M' := h.congr lam fun r => Step.abs r
theorem star_appL (h : M ⟶∗ M') : app M N ⟶∗ app M' N := h.congr (app · N) fun r => Step.applyLeft r
theorem star_appR (h : N ⟶∗ N') : app M N ⟶∗ app M N' := h.congr (app M ·) fun r => Step.applyRight r

theorem star_app (hM : M ⟶∗ M') (hN : N ⟶∗ N') : app M N ⟶∗ app M' N' :=
  calc app M N
      ⟶∗ app M' N  := star_appL hM
    _ ⟶∗ app M' N' := star_appR hN

theorem plus_abs (h : M ⟶⁺ M') : lam M ⟶⁺ lam M' := h.congr lam fun r => Step.abs r
theorem plus_appL (h : M ⟶⁺ M') : app M N ⟶⁺ app M' N := h.congr (app · N) fun r => Step.applyLeft r
theorem plus_appR (h : N ⟶⁺ N') : app M N ⟶⁺ app M N' := h.congr (app M ·) fun r => Step.applyRight r

/-- Conversion through a context that preserves single steps. -/
theorem equiv_congr (f : Term → Term) (hf : ∀ {x y : Term}, x ⟶ y → f x ⟶ f y)
    (h : M ⟷∗ M') : f M ⟷∗ f M' :=
  h.congr f fun s => by
    cases s with
    | fwd r => exact .fwd (hf r)
    | bwd r => exact .bwd (hf r)

theorem equiv_abs (h : M ⟷∗ M') : lam M ⟷∗ lam M' := equiv_congr lam Step.abs h

theorem equiv_app (hM : M ⟷∗ M') (hN : N ⟷∗ N') : app M N ⟷∗ app M' N' :=
  calc app M N
      ⟷∗ app M' N  := equiv_congr (app · N) Step.applyLeft hM
    _ ⟷∗ app M' N' := equiv_congr (app M' ·) Step.applyRight hN

end Congr

/-! ## Combinators -/

/-- `I := λx. x`. -/
abbrev I : Term := lam (var 0)
/-- `K := λx y. x`, the Church boolean `tru`. -/
abbrev K : Term := lam (lam (var 1))
/-- `λx y. y`, the Church boolean `fls`. -/
abbrev fls : Term := lam (lam (var 0))
/-- `ω := λx. x x`. -/
abbrev ω : Term := lam (app (var 0) (var 0))
/-- `Ω := ω ω`. -/
abbrev Ω : Term := app ω ω

abbrev term23 : Term := app (lam (app (var 0) (var 2))) (var 0)

#eval term23
#eval K
#eval fls
#eval Term.subst0 K term23
#eval Term.subst0 K (var 5)
#eval Ω

/-- The printer and substitution computing as expected (checked, not only
`#eval`ed): after substitution the free index `1` under the binder drops to `0`. -/
example : Term.subst0 K term23 = app (lam (app (var 0) (var 1))) K := rfl
example : Term.subst0 K (var 5) = var 4 := rfl
example : Term.subst0 (var 5) K = K := rfl

/-! ## Reductions -/

theorem I_app (M : Term) : app I M ⟶ M := Step.beta_of_eq (Term.shift_zero 0 M)

/-- `K M N ⟶⁺ M`, for arbitrary `M`, `N`. `M` must be shifted under the inner
binder of `K` and unshifted when that binder is consumed. -/
theorem K_app (M N : Term) : app (app K M) N ⟶⁺ M :=
  calc app (app K M) N
      ⟶ app (lam (Term.shift 1 0 M)) N := Step.applyLeft (Step.beta_of_eq rfl)
    _ ⟶⁺ M := .single (Step.beta_of_eq (Term.subst_shift N 0 M))

theorem fls_app (M N : Term) : app (app fls M) N ⟶⁺ N :=
  calc app (app fls M) N
      ⟶ app I N := Step.applyLeft (Step.beta_of_eq rfl)
    _ ⟶⁺ N := .single (I_app N)

/-- The example from `LambdaPure.lean`, as a `calc` chain. -/
example : app (app K (var 0)) (var 1) ⟶⁺ var 0 :=
  calc app (app K (var 0)) (var 1)
      ⟶ app (lam (var 1)) (var 1) := Step.applyLeft (Step.beta_of_eq rfl)
    _ ⟶⁺ var 0 := .single (Step.beta_of_eq rfl)

/-- The same reduction, counted: exactly two steps. -/
example : app (app K (var 0)) (var 1) ⟶^[2] var 0 :=
  ⟨_, Step.applyLeft (Step.beta_of_eq rfl), _, Step.beta_of_eq rfl, rfl⟩

example (M N : Term) : app (app K M) N ⟷∗ M := (K_app M N).toReflTransClo.toEquiv

/-! ### η, and why its side condition matters -/

/-- `λx. y x ⟶ y`: the free `y` is index `1` under the binder but `0` outside. -/
theorem eta_lowers_index : lam (app (var 1) (var 0)) ⟶ var 0 := Step.eta_of_eq rfl

#check WellFounded
/-- The old rule would give `λx. y x ⟶ var 1`, the wrong variable. -/
theorem not_eta_keeps_index : ¬ lam (app (var 1) (var 0)) ⟶ var 1 := by
  intro h
  rcases h.lam_inv with ⟨_, _, h⟩ | h
  · cases h
  · exact absurd h (by decide)

theorem ω_nf : Step.NormalForm ω := by
  rintro ⟨t, h⟩
  rcases h.lam_inv with ⟨M', hM, -⟩ | h
  · rcases hM.app_inv with ⟨_, h, -⟩ | ⟨_, h, -⟩ | ⟨_, h, -⟩
    · cases h
    · exact Step.var_nf 0 ⟨_, h⟩
    · exact Step.var_nf 0 ⟨_, h⟩
  · injection h with h
    exact Term.shift_ne_var t 0 h.symm

/-- The old rule would give `λx. x x ⟶ x`. -/
theorem ω_not_eta : ¬ ω ⟶ var 0 := fun h => ω_nf ⟨_, h⟩

theorem I_nf : Step.NormalForm I := by
  rintro ⟨t, h⟩
  rcases h.lam_inv with ⟨_, h, -⟩ | h
  · exact Step.var_nf 0 ⟨_, h⟩
  · cases h

theorem K_nf : Step.NormalForm K := by
  rintro ⟨t, h⟩
  rcases h.lam_inv with ⟨_, h, -⟩ | h
  · rcases h.lam_inv with ⟨_, h, -⟩ | h
    · exact Step.var_nf 1 ⟨_, h⟩
    · cases h
  · cases h

/-! ### The two βη critical pairs join trivially

Both overlaps of `beta` with `eta` produce *the same* term on both sides, so
they are joinable with `⟶∗`-reductions of length zero. -/

/-- η inside the operator of a β-redex: `(λx. M x) N`. -/
theorem crit_eta_beta (M N : Term) :
    app (lam (app (Term.shift 1 0 M) (var 0))) N ⟶ app M N ∧
    app (lam (app (Term.shift 1 0 M) (var 0))) N ⟶ app M N :=
  ⟨Step.beta_of_eq (by simp [Term.subst0, Term.subst]),
   Step.applyLeft Step.eta⟩

/-- β inside an η-redex: `λx. (λy. P) x`. -/
theorem crit_beta_eta (P : Term) :
    lam (app (Term.shift 1 0 (lam P)) (var 0)) ⟶ lam P ∧
    lam (app (Term.shift 1 0 (lam P)) (var 0)) ⟶ lam P :=
  ⟨Step.eta,
   Step.abs (Step.beta_of_eq (Term.subst_var_shift 0 P))⟩

/-! ### Non-determinism, and a fork joined with `↓` -/

abbrev forkSrc : Term := app ω (app I (var 0))
abbrev forkL : Term := app (app I (var 0)) (app I (var 0))
abbrev forkR : Term := app ω (var 0)

theorem fork_beta : forkSrc ⟶ forkL := Step.beta_of_eq rfl
theorem fork_inner : forkSrc ⟶ forkR := Step.applyRight (I_app _)

theorem not_deterministic : ¬ Step.Deterministic := fun h =>
  absurd (h fork_beta fork_inner) (by decide)

example : ¬ (theReduction Term).Deterministic := not_deterministic

example : forkL ↑ forkR := ⟨forkSrc, .single fork_beta, .single fork_inner⟩

theorem fork_join : forkL ↓ forkR :=
  ⟨app (var 0) (var 0),
   calc forkL
       ⟶∗ app (var 0) (app I (var 0)) := .single (Step.applyLeft (I_app _))
     _ ⟶ app (var 0) (var 0)          := Step.applyRight (I_app _),
   .single (Step.beta_of_eq rfl)⟩

/-! ### `Ω`: an infinite loop -/

theorem Ω_loop : Ω ⟶ Ω := Step.beta_of_eq rfl

/-- `Ω` reduces only to itself. -/
theorem Ω_step {t : Term} (h : Ω ⟶ t) : t = Ω := by
  rcases h.app_inv with ⟨P, hP, rfl⟩ | ⟨_, h, -⟩ | ⟨_, h, -⟩
  · cases hP; rfl
  · exact absurd ⟨_, h⟩ ω_nf
  · exact absurd ⟨_, h⟩ ω_nf

theorem Ω_reach {s t : Term} (h : s ⟶∗ t) : s = Ω → t = Ω := by
  induction h with
  | refl        => exact id
  | tail _ r ih => intro hs; cases ih hs; exact Ω_step r

theorem Ω_not_normalizing : ¬ Step.Normalizing Ω := by
  rintro ⟨n, hn, hnf⟩
  cases Ω_reach hn rfl
  exact hnf ⟨Ω, Ω_loop⟩

/-- A term that reduces to itself is not strongly normalizing. -/
theorem not_SN_of_loop {t : Term} (h : t ⟶ t) : ¬ Step.SN t := by
  intro ht
  induction ht with
  | intro x _ ih => exact ih x h h

theorem not_stronglyNormalizing : ¬ Step.StronglyNormalizing :=
  fun hsn => not_SN_of_loop Ω_loop (hsn Ω)

theorem not_weaklyNormalizing : ¬ Step.WeaklyNormalizing :=
  fun hwn => Ω_not_normalizing (hwn Ω)

/-! ### `K I Ω`: normalizing, but not strongly normalizing -/

abbrev KIΩ : Term := app (app K I) Ω

theorem KIΩ_normalFormOf : Step.NormalFormOf KIΩ I :=
  ⟨(K_app I Ω).toReflTransClo, I_nf⟩

theorem KIΩ_normalizing : Step.Normalizing KIΩ := ⟨I, KIΩ_normalFormOf⟩

theorem KIΩ_not_SN : ¬ Step.SN KIΩ := not_SN_of_loop (Step.applyRight Ω_loop)

end LambdaPure
end NegationInterpretations
