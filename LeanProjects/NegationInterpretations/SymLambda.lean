import LeanProjects.ARS.ARS

/-!
# M4 — Barbanera–Berardi symmetric λ-calculus (Parigot §4.1)

The "source" calculus for the translation theorem in §4.2: typed with `∧`/`∨`
and an involutive negation `¬`. As in `SymLambdaMu.lean`, this is really a
mutually recursive pair of sorts — `Tm` (positive terms) and `Cmd` (the "named
terms" `u*v`, of type `⊥`) — since `¬`-intro binds a *command*, not a term:
`Γ,x:A ⊢ u:⊥ / Γ ⊢ λx.u:¬A` only parses if that `u` is a command.

Unlike `SymLambdaMu.lean`, *every* reduction rule here — `(β)`, `(β⊥)`, `(π)`,
`(π⊥)` — is `Cmd → Cmd`: there is no `Tm`-level application former in this
calculus at all (no counterpart to `SymLambdaMu`'s `(R1)`/`(R2)`), so reduction
is registered on `Cmd`, not `Tm`.

Reused wholesale from `SymLambdaMu.lean`'s development: the weakening /
substitution-preserves-typing proof technique (mutual recursion via `match`,
since Lean's `induction` **tactic** refuses mutually inductive families), and
the "invert via a generic index, relate to the *actual* index only after the
match" trick for typing rules whose conclusion type is a compound expression
(`neg A` there; `and`/`or`/`neg` here).
-/

namespace NegationInterpretations
namespace SymLambda

open Reduce

/-! ## Types

`A := P | ¬P | A∧B | A∨B`, with an involutive negation defined by the four
equations from the paper. Unlike `SymLambdaMu.lean`'s `Ty` (where `neg` is
`rfl`-involutive case-by-case), `∧`/`∨` recurse, so `neg_neg` needs induction. -/

inductive Ty where
  | atom : Nat → Ty
  | negAtom : Nat → Ty
  | and : Ty → Ty → Ty
  | or : Ty → Ty → Ty
  deriving DecidableEq

namespace Ty

def neg : Ty → Ty
  | atom n => negAtom n
  | negAtom n => atom n
  | and A B => or A.neg B.neg
  | or A B => and A.neg B.neg

@[simp] theorem neg_neg (A : Ty) : A.neg.neg = A := by
  induction A with
  | atom _ | negAtom _ => rfl
  | and A B ihA ihB => simp only [neg, ihA, ihB]
  | or A B ihA ihB => simp only [neg, ihA, ihB]

end Ty

open Ty

/-! ## Terms and commands (de Bruijn, one variable sort)

Only `lam` binds (across a command, `¬`-introduction); `pair`/`inl`/`inr` don't
bind at all. `Cmd.cut u v` is `u*v`. -/

mutual
inductive Tm where
  | var : Nat → Tm
  | pair : Tm → Tm → Tm
  | inl : Tm → Tm
  | inr : Tm → Tm
  | lam : Cmd → Tm
  deriving DecidableEq
inductive Cmd where
  | cut : Tm → Tm → Cmd
  deriving DecidableEq
end

open Tm Cmd

/-! ## Pretty printing

`#n` for the de Bruijn index; `⟨u, v⟩`/`σ₁(u)`/`σ₂(u)` and `u * v` matching the
paper's own notation for pairing, injection and the named term/"cut". Every
compound subexpression is fully parenthesized. -/

def Ty.toString : Ty → String
  | .atom n => s!"P{n}"
  | .negAtom n => s!"¬P{n}"
  | .and A B => s!"({A.toString} ∧ {B.toString})"
  | .or A B => s!"({A.toString} ∨ {B.toString})"

instance : ToString Ty := ⟨Ty.toString⟩

mutual
def Tm.toString : Tm → String
  | .var n => s!"#{n}"
  | .pair u v => s!"⟨{u.toString}, {v.toString}⟩"
  | .inl u => s!"σ₁({u.toString})"
  | .inr u => s!"σ₂({u.toString})"
  | .lam c => s!"(λ. {Cmd.toString c})"
def Cmd.toString : Cmd → String
  | .cut u v => s!"({Tm.toString u} * {Tm.toString v})"
end

instance : ToString Tm := ⟨Tm.toString⟩
instance : ToString Cmd := ⟨Cmd.toString⟩

/-! ## Shifting and substitution -/

mutual
def Tm.shift (d : Nat) : Nat → Tm → Tm
  | c, .var n => if n < c then .var n else .var (n + d)
  | c, .pair u v => .pair (Tm.shift d c u) (Tm.shift d c v)
  | c, .inl u => .inl (Tm.shift d c u)
  | c, .inr u => .inr (Tm.shift d c u)
  | c, .lam cm => .lam (Cmd.shift d (c + 1) cm)
def Cmd.shift (d : Nat) : Nat → Cmd → Cmd
  | c, .cut u v => .cut (Tm.shift d c u) (Tm.shift d c v)
end

mutual
def Tm.subst (v : Tm) : Nat → Tm → Tm
  | n, .var k =>
      if k < n then .var k
      else if k = n then Tm.shift n 0 v
      else .var (k - 1)
  | n, .pair u w => .pair (Tm.subst v n u) (Tm.subst v n w)
  | n, .inl u => .inl (Tm.subst v n u)
  | n, .inr u => .inr (Tm.subst v n u)
  | n, .lam cm => .lam (Cmd.subst v (n + 1) cm)
def Cmd.subst (v : Tm) : Nat → Cmd → Cmd
  | n, .cut u w => .cut (Tm.subst v n u) (Tm.subst v n w)
end

/-! ## Typing -/

mutual
inductive Typed : List Ty → Tm → Ty → Prop where
  | var {Γ n A} : Γ[n]? = some A → Typed Γ (.var n) A
  | pair {Γ u v A B} : Typed Γ u A → Typed Γ v B → Typed Γ (.pair u v) (and A B)
  | inl {Γ u A B} : Typed Γ u A → Typed Γ (.inl u) (or A B)
  | inr {Γ u A B} : Typed Γ u B → Typed Γ (.inr u) (or A B)
  | lam {Γ c A} : CmdTyped (A :: Γ) c → Typed Γ (.lam c) (neg A)
inductive CmdTyped : List Ty → Cmd → Prop where
  | cut {Γ u v A} : Typed Γ u (neg A) → Typed Γ v A → CmdTyped Γ (.cut u v)
end

/-! ## Weakening (same technique as `SymLambdaMu.lean`) -/

mutual
theorem weaken_tm :
    ∀ {Γ' v A} (Γ₀ Γ Δ : List Ty), Γ' = Γ₀ ++ Γ → Typed Γ' v A →
      Typed (Γ₀ ++ Δ ++ Γ) (Tm.shift Δ.length Γ₀.length v) A := by
  intro Γ' v A Γ₀ Γ Δ hΓ' h
  match v, A, h with
  | _, _, .var (Γ := Γ') (n := n) (A := A') hget =>
      subst hΓ'
      simp only [Tm.shift]
      split
      · rename_i hlt
        refine Typed.var ?_
        have hlt' : n < (Γ₀ ++ Δ).length := by simp; omega
        rw [List.getElem?_append_left hlt', List.getElem?_append_left hlt]
        rwa [List.getElem?_append_left hlt] at hget
      · rename_i hge
        refine Typed.var ?_
        have h1 : Γ₀.length ≤ n := by omega
        have h2 : (Γ₀ ++ Δ).length ≤ n + Δ.length := by simp; omega
        rw [List.getElem?_append_right h2]
        rw [List.getElem?_append_right h1] at hget
        have heq : n + Δ.length - (Γ₀ ++ Δ).length = n - Γ₀.length := by simp; omega
        rwa [heq]
  | _, _, .pair (Γ := Γ') (u := u') (v := v') (A := A') (B := B') hu hv =>
      simp only [Tm.shift]
      exact Typed.pair (weaken_tm Γ₀ Γ Δ hΓ' hu) (weaken_tm Γ₀ Γ Δ hΓ' hv)
  | _, _, .inl (Γ := Γ') (u := u') (A := A') (B := B') hu =>
      simp only [Tm.shift]
      exact Typed.inl (weaken_tm Γ₀ Γ Δ hΓ' hu)
  | _, _, .inr (Γ := Γ') (u := u') (A := A') (B := B') hu =>
      simp only [Tm.shift]
      exact Typed.inr (weaken_tm Γ₀ Γ Δ hΓ' hu)
  | _, _, .lam (Γ := Γ') (c := c') (A := A') hc =>
      simp only [Tm.shift]
      refine Typed.lam ?_
      have := weaken_cmd (A' :: Γ₀) Γ Δ (by rw [hΓ']; rfl) hc
      simpa using this
theorem weaken_cmd :
    ∀ {Γ' c} (Γ₀ Γ Δ : List Ty), Γ' = Γ₀ ++ Γ → CmdTyped Γ' c →
      CmdTyped (Γ₀ ++ Δ ++ Γ) (Cmd.shift Δ.length Γ₀.length c) := by
  intro Γ' c Γ₀ Γ Δ hΓ' h
  match c, h with
  | _, .cut (Γ := Γ') (u := u') (v := v') (A := A') hu hv =>
      exact .cut (weaken_tm Γ₀ Γ Δ hΓ' hu) (weaken_tm Γ₀ Γ Δ hΓ' hv)
end

/-! ## Substitution preserves typing -/

mutual
theorem subst_tm_typed :
    ∀ {Γ v A}, Typed Γ v A →
    ∀ {Γ'' u B} (Γ₁ : List Ty), Γ'' = Γ₁ ++ A :: Γ → Typed Γ'' u B →
      Typed (Γ₁ ++ Γ) (Tm.subst v Γ₁.length u) B := by
  intro Γ v A hv Γ'' u B Γ₁ hΓ'' h
  match u, B, h with
  | _, _, .var (Γ := Γ'') (n := n) (A := B') hget =>
      subst hΓ''
      simp only [Tm.subst]
      split
      · rename_i hlt
        refine Typed.var ?_
        rw [List.getElem?_append_left hlt]
        rwa [List.getElem?_append_left hlt] at hget
      · rename_i hne
        split
        · rename_i heq
          subst heq
          have hB : B' = A := by
            have := hget
            rw [List.getElem?_append_right (Nat.le_refl _)] at this
            simpa using this.symm
          subst hB
          exact weaken_tm [] Γ Γ₁ rfl hv
        · rename_i hgt
          refine Typed.var ?_
          have h1 : Γ₁.length ≤ n := by omega
          rw [List.getElem?_append_right (by omega : Γ₁.length ≤ n - 1)]
          rw [List.getElem?_append_right h1] at hget
          have heq : n - Γ₁.length = (n - 1 - Γ₁.length) + 1 := by omega
          rw [heq] at hget
          simpa using hget
  | _, _, .pair (Γ := Γ'') (u := u') (v := v') (A := A') (B := B') hu hw =>
      simp only [Tm.subst]
      exact Typed.pair (subst_tm_typed hv Γ₁ hΓ'' hu) (subst_tm_typed hv Γ₁ hΓ'' hw)
  | _, _, .inl (Γ := Γ'') (u := u') (A := A') (B := B') hu =>
      simp only [Tm.subst]
      exact Typed.inl (subst_tm_typed hv Γ₁ hΓ'' hu)
  | _, _, .inr (Γ := Γ'') (u := u') (A := A') (B := B') hu =>
      simp only [Tm.subst]
      exact Typed.inr (subst_tm_typed hv Γ₁ hΓ'' hu)
  | _, _, .lam (Γ := Γ'') (c := c') (A := A') hc =>
      simp only [Tm.subst]
      refine Typed.lam ?_
      have := subst_cmd_typed hv (A' :: Γ₁) (by rw [hΓ'']; rfl) hc
      simpa using this
theorem subst_cmd_typed :
    ∀ {Γ v A}, Typed Γ v A →
    ∀ {Γ'' c} (Γ₁ : List Ty), Γ'' = Γ₁ ++ A :: Γ → CmdTyped Γ'' c →
      CmdTyped (Γ₁ ++ Γ) (Cmd.subst v Γ₁.length c) := by
  intro Γ v A hv Γ'' c Γ₁ hΓ'' h
  match c, h with
  | _, .cut (Γ := Γ'') (u := u') (v := v') (A := A') hu hv' =>
      exact .cut (subst_tm_typed hv Γ₁ hΓ'' hu) (subst_tm_typed hv Γ₁ hΓ'' hv')
end

/-! ## Reduction

All four rules — `(β)`, `(β⊥)`, `(π)`, `(π⊥)` — are `Cmd → Cmd`; there is no
`Tm`-level reduction former at all in this calculus (`Step` below exists only
to let reduction pass *through* `pair`/`inl`/`inr`/`lam`'s subterms — the
congruence closure). `(π)`/`(π⊥)` each split into two rules by injection index. -/

mutual
inductive Step : Tm → Tm → Prop where
  | pairL {u u' v} : Step u u' → Step (.pair u v) (.pair u' v)
  | pairR {u v v'} : Step v v' → Step (.pair u v) (.pair u v')
  | inl {u u'} : Step u u' → Step (.inl u) (.inl u')
  | inr {u u'} : Step u u' → Step (.inr u) (.inr u')
  | lamCtx {c c'} : CmdStep c c' → Step (.lam c) (.lam c')
inductive CmdStep : Cmd → Cmd → Prop where
  | beta {c v} : CmdStep (.cut (.lam c) v) (Cmd.subst v 0 c)
  | betaBot {u c} : CmdStep (.cut u (.lam c)) (Cmd.subst u 0 c)
  | piL {u1 u2 v} : CmdStep (.cut (.pair u1 u2) (.inl v)) (.cut u1 v)
  | piR {u1 u2 v} : CmdStep (.cut (.pair u1 u2) (.inr v)) (.cut u2 v)
  | piBotL {u1 u2 v} : CmdStep (.cut (.inl v) (.pair u1 u2)) (.cut v u1)
  | piBotR {u1 u2 v} : CmdStep (.cut (.inr v) (.pair u1 u2)) (.cut v u2)
  | cutL {u u' v} : Step u u' → CmdStep (.cut u v) (.cut u' v)
  | cutR {u v v'} : Step v v' → CmdStep (.cut u v) (.cut u v')
end

instance : Reduction Cmd := ⟨CmdStep⟩

open scoped Reduction.Notation

/-! ## Inversion lemmas

Each stated with a *free* target type, so the underlying `match` never has to
unify two already-fixed compound expressions (which Lean's dependent pattern
matcher can't do for a non-constructor function like `neg`/`and`/`or`-nesting)
— exactly the `SymLambdaMu.lean` `mu_inv` trick, generalized to every
constructor here. Callers relate the free type to a specific compound shape
*afterwards*, by ordinary equational reasoning on `Ty` values. -/

theorem lam_inv {Γ c B} (h : Typed Γ (.lam c) B) : CmdTyped (Ty.neg B :: Γ) c := by
  match h with
  | .lam hc => rw [Ty.neg_neg]; exact hc

theorem pair_inv {Γ u1 u2 B} (h : Typed Γ (.pair u1 u2) B) :
    ∃ A1 B1, B = Ty.and A1 B1 ∧ Typed Γ u1 A1 ∧ Typed Γ u2 B1 := by
  match h with
  | .pair hu1 hu2 => exact ⟨_, _, rfl, hu1, hu2⟩

theorem inl_inv {Γ u B} (h : Typed Γ (.inl u) B) :
    ∃ A1 B1, B = Ty.or A1 B1 ∧ Typed Γ u A1 := by
  match h with
  | .inl hu => exact ⟨_, _, rfl, hu⟩

theorem inr_inv {Γ u B} (h : Typed Γ (.inr u) B) :
    ∃ A1 B1, B = Ty.or A1 B1 ∧ Typed Γ u B1 := by
  match h with
  | .inr hu => exact ⟨_, _, rfl, hu⟩

/-! ## Subject reduction -/

mutual
theorem subject_reduction_tm : ∀ {Γ u u' A}, Typed Γ u A → Step u u' → Typed Γ u' A := by
  intro Γ u u' A h hstep
  match u, u', hstep with
  | _, _, .pairL hs =>
      match h with
      | .pair hu hv => exact .pair (subject_reduction_tm hu hs) hv
  | _, _, .pairR hs =>
      match h with
      | .pair hu hv => exact .pair hu (subject_reduction_tm hv hs)
  | _, _, .inl hs =>
      match h with
      | .inl hu => exact .inl (subject_reduction_tm hu hs)
  | _, _, .inr hs =>
      match h with
      | .inr hu => exact .inr (subject_reduction_tm hu hs)
  | _, _, .lamCtx hs =>
      match h with
      | .lam hc => exact .lam (subject_reduction_cmd hc hs)
theorem subject_reduction_cmd : ∀ {Γ c c'}, CmdTyped Γ c → CmdStep c c' → CmdTyped Γ c' := by
  intro Γ c c' h hstep
  match c, c', hstep with
  | _, _, .beta (c := c') (v := v') =>
      match h with
      | .cut (A := A') hlam hv =>
        have hc : CmdTyped (A' :: Γ) c' := Ty.neg_neg A' ▸ lam_inv hlam
        have := subst_cmd_typed hv [] rfl hc
        simpa using this
  | _, _, .betaBot (u := u') (c := c') =>
      match h with
      | .cut (A := A') hu hlam =>
        have hc : CmdTyped (neg A' :: Γ) c' := lam_inv hlam
        have := subst_cmd_typed hu [] rfl hc
        simpa using this
  | _, _, .piL (u1 := u1) (u2 := u2) (v := v') =>
      match h with
      | .cut (A := A') hpair hinl =>
        obtain ⟨A1, B1, hAB, hu1, _⟩ := pair_inv hpair
        obtain ⟨C1, D1, hCD, hv⟩ := inl_inv hinl
        subst hCD
        simp only [neg] at hAB
        injection hAB with hC1 hD1
        exact .cut (hC1.symm ▸ hu1) hv
  | _, _, .piR (u1 := u1) (u2 := u2) (v := v') =>
      match h with
      | .cut (A := A') hpair hinr =>
        obtain ⟨A1, B1, hAB, _, hu2⟩ := pair_inv hpair
        obtain ⟨C1, D1, hCD, hv⟩ := inr_inv hinr
        subst hCD
        simp only [neg] at hAB
        injection hAB with hC1 hD1
        exact .cut (hD1.symm ▸ hu2) hv
  | _, _, .piBotL (u1 := u1) (u2 := u2) (v := v') =>
      match h with
      | .cut (A := A') hinl hpair =>
        obtain ⟨A1, B1, hAB, hu1, _⟩ := pair_inv hpair
        obtain ⟨C1, D1, hCD, hv⟩ := inl_inv hinl
        subst hAB
        simp only [neg] at hCD
        injection hCD with hC1 hD1
        exact .cut (hC1.symm ▸ hv) hu1
  | _, _, .piBotR (u1 := u1) (u2 := u2) (v := v') =>
      match h with
      | .cut (A := A') hinr hpair =>
        obtain ⟨A1, B1, hAB, _, hu2⟩ := pair_inv hpair
        obtain ⟨C1, D1, hCD, hv⟩ := inr_inv hinr
        subst hAB
        simp only [neg] at hCD
        injection hCD with hC1 hD1
        exact .cut (hD1.symm ▸ hv) hu2
  | _, _, .cutL hs =>
      match h with
      | .cut hu hv => exact .cut (subject_reduction_tm hu hs) hv
  | _, _, .cutR hs =>
      match h with
      | .cut hu hv => exact .cut hu (subject_reduction_tm hv hs)
end

end SymLambda
end NegationInterpretations
