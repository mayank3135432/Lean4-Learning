import LeanProjects.ARS.ARS

/-!
# M3 — Symmetric λμ-calculus (Parigot §3.2)

The core target calculus: λμ-calculus (§3.1) extended with an *involutive*
negation by reusing μ-abstraction and named terms as negation's introduction and
elimination. Unlike plain λμ-calculus (`LambdaMu.lean`, M2), there is only **one**
sort of variable — "this is the drastic solution we adopt … to better capture the
essence of an involutive negation."

As in `LambdaMu.lean`, `Tm`/`Cmd` are a mutually recursive pair rather than one
fused constructor: `μx.[u]v` is genuinely `Tm.mu` wrapping a `Cmd.named u v`, and
this reading is exactly what makes the reduction rules parse consistently —
`(R2) (μx.u)v` (an application, `Tm → Tm`) and `(R3) [μx.u]v` (a named term,
`Cmd → Cmd`) are the *same* underlying redex `μx.c` occupying two different
syntactic positions, which is precisely the paper's account of why the system is
non-confluent.

## Scope

`(R2)` (the structural μ-substitution "communication between `→` and `¬`") is
**deferred** — it is not needed by anything else in the plan: the paper's own
headline theorem in §4 explicitly restricts to the `(R1)`/`(R3)`/`(R4)` fragment,
precisely *because* it avoids `(R2)`. Types, terms, typing, substitution,
`(R1)`, `(R3)`, `(R4)`, `(S1)`, `(S2)`, `(S3)`, and full subject reduction for
this fragment are given in full.
-/

namespace NegationInterpretations
namespace SymLambdaMu

open Reduce

/-! ## Types

The restricted 4-clause grammar `A := P | ¬P | A→B | ¬(A→B)` — encoded directly
(rather than as a general recursive type with a "smart" `neg`) so that negation
is a literal involution, provable by `rfl` in each of the four cases. -/

inductive Ty where
  | atom : Nat → Ty
  | negAtom : Nat → Ty
  | arrow : Ty → Ty → Ty
  | negArrow : Ty → Ty → Ty
  deriving DecidableEq

namespace Ty

def neg : Ty → Ty
  | atom n => negAtom n
  | negAtom n => atom n
  | arrow A B => negArrow A B
  | negArrow A B => arrow A B

@[simp] theorem neg_neg (A : Ty) : A.neg.neg = A := by cases A <;> rfl

end Ty

open Ty

/-! ## Terms and commands (de Bruijn, one shared variable sort)

`mu` binds a variable across a *command*; `Cmd.named u v` is `[u]v`. Both `lam`
and `mu` bind into the *same* index space, since there is only one sort of
variable — unlike `LambdaMu.lean`'s two independent counters, substitution here
needs only a single cutoff. -/

mutual
inductive Tm where
  | var : Nat → Tm
  | lam : Tm → Tm
  | app : Tm → Tm → Tm
  | mu : Cmd → Tm
  deriving DecidableEq
inductive Cmd where
  | named : Tm → Tm → Cmd
  deriving DecidableEq
end

open Tm Cmd

/-! ## Pretty printing

`#n` for the (single-sort) de Bruijn index; `[u]v` for a named command, matching
the paper's own notation. Every compound subexpression is fully parenthesized. -/

def Ty.toString : Ty → String
  | .atom n => s!"P{n}"
  | .negAtom n => s!"¬P{n}"
  | .arrow A B => s!"({A.toString} → {B.toString})"
  | .negArrow A B => s!"¬({A.toString} → {B.toString})"

instance : ToString Ty := ⟨Ty.toString⟩

mutual
def Tm.toString : Tm → String
  | .var n => s!"#{n}"
  | .lam u => s!"(λ. {u.toString})"
  | .app t u => s!"({t.toString}) {u.toString}"
  | .mu c => s!"(μ. {Cmd.toString c})"
def Cmd.toString : Cmd → String
  | .named u v => s!"[{Tm.toString u}]{Tm.toString v}"
end

instance : ToString Tm := ⟨Tm.toString⟩
instance : ToString Cmd := ⟨Cmd.toString⟩

/-! ## Shifting and substitution (single index space) -/

mutual
def Tm.shift (d : Nat) : Nat → Tm → Tm
  | c, .var n => if n < c then .var n else .var (n + d)
  | c, .lam u => .lam (Tm.shift d (c + 1) u)
  | c, .app t u => .app (Tm.shift d c t) (Tm.shift d c u)
  | c, .mu cm => .mu (Cmd.shift d (c + 1) cm)
def Cmd.shift (d : Nat) : Nat → Cmd → Cmd
  | c, .named u v => .named (Tm.shift d c u) (Tm.shift d c v)
end

mutual
def Tm.subst (v : Tm) : Nat → Tm → Tm
  | n, .var k =>
      if k < n then .var k
      else if k = n then Tm.shift n 0 v
      else .var (k - 1)
  | n, .lam u => .lam (Tm.subst v (n + 1) u)
  | n, .app t u => .app (Tm.subst v n t) (Tm.subst v n u)
  | n, .mu cm => .mu (Cmd.subst v (n + 1) cm)
def Cmd.subst (v : Tm) : Nat → Cmd → Cmd
  | n, .named u w => .named (Tm.subst v n u) (Tm.subst v n w)
end

/-- `u[v/x]` — substitute `v` for the outermost bound variable. -/
def Tm.subst0 (v u : Tm) : Tm := Tm.subst v 0 u

/-! ## Typing

`Γ` is the single shared context. `CmdTyped` carries no type index (commands
have type `⊥`, which — as in §2.4's diagnosis and §3's fix — is deliberately
*not* a member of `Ty`). -/

mutual
inductive Typed : List Ty → Tm → Ty → Prop where
  | var {Γ n A} : Γ[n]? = some A → Typed Γ (.var n) A
  | lam {Γ u A B} : Typed (A :: Γ) u B → Typed Γ (.lam u) (arrow A B)
  | app {Γ t u A B} : Typed Γ t (arrow A B) → Typed Γ u A → Typed Γ (.app t u) B
  | mu {Γ c A} : CmdTyped (A :: Γ) c → Typed Γ (.mu c) (neg A)
inductive CmdTyped : List Ty → Cmd → Prop where
  | named {Γ u v A} : Typed Γ u (neg A) → Typed Γ v A → CmdTyped Γ (.named u v)
end

/-! ## Weakening

Inserting `Δ` at position `Γ₀` into the context is harmless: proved by induction
on the *derivation*, which is fine here (unlike a naive `induction` **tactic**
call, which Lean refuses for a mutually-inductive family — "consider using
`cases`") because the proof is written as an explicit `mutual` pair of
recursive functions, using `match … with` to pattern-match the derivation
directly rather than the `induction` tactic. -/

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
  | _, _, .lam (Γ := Γ') (u := u') (A := A') (B := B') hbody =>
      simp only [Tm.shift]
      refine Typed.lam ?_
      have := weaken_tm (A' :: Γ₀) Γ Δ (by rw [hΓ']; rfl) hbody
      simpa using this
  | _, _, .app (Γ := Γ') (t := t') (u := u') (A := A') (B := B') ht hu =>
      simp only [Tm.shift]
      exact Typed.app (weaken_tm Γ₀ Γ Δ hΓ' ht) (weaken_tm Γ₀ Γ Δ hΓ' hu)
  | _, _, .mu (Γ := Γ') (c := c') (A := A') hc =>
      simp only [Tm.shift]
      refine Typed.mu ?_
      have := weaken_cmd (A' :: Γ₀) Γ Δ (by rw [hΓ']; rfl) hc
      simpa using this
theorem weaken_cmd :
    ∀ {Γ' c} (Γ₀ Γ Δ : List Ty), Γ' = Γ₀ ++ Γ → CmdTyped Γ' c →
      CmdTyped (Γ₀ ++ Δ ++ Γ) (Cmd.shift Δ.length Γ₀.length c) := by
  intro Γ' c Γ₀ Γ Δ hΓ' h
  match c, h with
  | _, .named (Γ := Γ') (u := u') (v := v') (A := A') hu hv =>
      exact .named (weaken_tm Γ₀ Γ Δ hΓ' hu) (weaken_tm Γ₀ Γ Δ hΓ' hv)
end

/-! ## Substitution preserves typing

The generalized substitution lemma, threading an arbitrary-depth context split
`Γ₁ ++ A :: Γ` so the induction goes through under `lam`/`mu` binders. The
"exact hit" case (substituting for the variable *at* the removed slot) calls
`weaken_tm` to relocate `v` from its home context `Γ` out to `Γ₁ ++ Γ`. -/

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
  | _, _, .lam (Γ := Γ'') (u := u') (A := A') (B := B') hbody =>
      simp only [Tm.subst]
      refine Typed.lam ?_
      have := subst_tm_typed hv (A' :: Γ₁) (by rw [hΓ'']; rfl) hbody
      simpa using this
  | _, _, .app (Γ := Γ'') (t := t') (u := u') (A := A') (B := B') ht hu =>
      simp only [Tm.subst]
      exact Typed.app (subst_tm_typed hv Γ₁ hΓ'' ht) (subst_tm_typed hv Γ₁ hΓ'' hu)
  | _, _, .mu (Γ := Γ'') (c := c') (A := A') hc =>
      simp only [Tm.subst]
      refine Typed.mu ?_
      have := subst_cmd_typed hv (A' :: Γ₁) (by rw [hΓ'']; rfl) hc
      simpa using this
theorem subst_cmd_typed :
    ∀ {Γ v A}, Typed Γ v A →
    ∀ {Γ'' c} (Γ₁ : List Ty), Γ'' = Γ₁ ++ A :: Γ → CmdTyped Γ'' c →
      CmdTyped (Γ₁ ++ Γ) (Cmd.subst v Γ₁.length c) := by
  intro Γ v A hv Γ'' c Γ₁ hΓ'' h
  match c, h with
  | _, .named (Γ := Γ'') (u := u') (v := v') (A := A') hu hv' =>
      exact .named (subst_tm_typed hv Γ₁ hΓ'' hu) (subst_tm_typed hv Γ₁ hΓ'' hv')
end

/-! ## Strengthening

The converse of weakening — needed for `(S1)`/`(S2)`/`(S3)`'s subject
reduction, since those rules go from a term *with* an extra binder to one
without it. Proved by induction on the term's own structure (not on the
derivation), inverting the given typing fact at each constructor — safe
because every `Typed`/`CmdTyped` rule here is syntax-directed (no rule like
`TypedLambda.lean`'s `dneg` retypes a term without matching its shape). -/

mutual
theorem strengthen_tm :
    ∀ {Γ₁ Γ Δ} (u : Tm) {A},
      Typed (Γ₁ ++ Δ ++ Γ) (Tm.shift Δ.length Γ₁.length u) A → Typed (Γ₁ ++ Γ) u A := by
  intro Γ₁ Γ Δ u A h
  match u with
  | .var n =>
    simp only [Tm.shift] at h
    split at h
    · rename_i hlt
      cases h with
      | var hget =>
        refine Typed.var ?_
        have hlt' : n < (Γ₁ ++ Δ).length := by simp; omega
        rw [List.getElem?_append_left hlt', List.getElem?_append_left hlt] at hget
        rwa [List.getElem?_append_left hlt]
    · rename_i hge
      cases h with
      | var hget =>
        refine Typed.var ?_
        have h1 : Γ₁.length ≤ n := by omega
        have h2 : (Γ₁ ++ Δ).length ≤ n + Δ.length := by simp; omega
        rw [List.getElem?_append_right h2] at hget
        rw [List.getElem?_append_right h1]
        have heq : n + Δ.length - (Γ₁ ++ Δ).length = n - Γ₁.length := by simp; omega
        rwa [heq] at hget
  | .lam u' =>
    simp only [Tm.shift] at h
    cases h with
    | lam hbody =>
      refine Typed.lam ?_
      exact strengthen_tm (Γ₁ := _ :: Γ₁) u' hbody
  | .app t' u' =>
    simp only [Tm.shift] at h
    cases h with
    | app ht hu => exact Typed.app (strengthen_tm t' ht) (strengthen_tm u' hu)
  | .mu c' =>
    simp only [Tm.shift] at h
    cases h with
    | mu hc =>
      refine Typed.mu ?_
      exact strengthen_cmd (Γ₁ := _ :: Γ₁) c' hc
theorem strengthen_cmd :
    ∀ {Γ₁ Γ Δ} (c : Cmd),
      CmdTyped (Γ₁ ++ Δ ++ Γ) (Cmd.shift Δ.length Γ₁.length c) → CmdTyped (Γ₁ ++ Γ) c := by
  intro Γ₁ Γ Δ c h
  match c with
  | .named u' v' =>
    simp only [Cmd.shift] at h
    cases h with
    | named hu hv => exact .named (strengthen_tm u' hu) (strengthen_tm v' hv)
end

/-! ## Reduction

`(R1)` is ordinary β; `(R3)`/`(R4)` are the two "μ-reduction" rules acting on
*named terms* (Cmd → Cmd) rather than on applications, avoiding the harder
structural `(R2)` entirely (see the module docstring). `(S1)`–`(S3)` are the
η-like simplification rules — as in `LambdaMu.lean`, their side conditions
("`x` has no free occurrence in `u`") are automatic with de Bruijn indices:
stating the rule against `shift 1 0 u` is exactly as general as a
side-conditioned arbitrary term. -/

mutual
inductive Step : Tm → Tm → Prop where
  | beta {u v} : Step (.app (.lam u) v) (Tm.subst0 v u)
  | etaLam {u} : Step (.lam (.app (Tm.shift 1 0 u) (.var 0))) u
  | etaMu1 {u} : Step (.mu (.named (.var 0) (Tm.shift 1 0 u))) u
  | etaMu2 {u} : Step (.mu (.named (Tm.shift 1 0 u) (.var 0))) u
  | lam {u u'} : Step u u' → Step (.lam u) (.lam u')
  | appL {t t' u} : Step t t' → Step (.app t u) (.app t' u)
  | appR {t u u'} : Step u u' → Step (.app t u) (.app t u')
  | muCtx {c c'} : CmdStep c c' → Step (.mu c) (.mu c')
inductive CmdStep : Cmd → Cmd → Prop where
  | r3 {c v} : CmdStep (.named (.mu c) v) (Cmd.subst v 0 c)
  | r4 {u c} : CmdStep (.named u (.mu c)) (Cmd.subst u 0 c)
  | namedL {u u' v} : Step u u' → CmdStep (.named u v) (.named u' v)
  | namedR {u v v'} : Step v v' → CmdStep (.named u v) (.named u v')
end

instance : Reduction Tm := ⟨Step⟩

open scoped Reduction.Notation

/-- Inversion for `mu`, phrased so the interesting index (`B`) is a free
variable at match time — pattern-matching a hypothesis whose type is *already*
`neg`-shaped (a genuine function application, not a bare variable) confuses the
dependent pattern matcher, so this relates back to `neg` only *after* the match,
via `Ty.neg_neg`. -/
theorem mu_inv {Γ c B} (h : Typed Γ (.mu c) B) : CmdTyped (Ty.neg B :: Γ) c := by
  match h with
  | .mu hc =>
    rw [Ty.neg_neg]
    exact hc

/-! ## Subject reduction

For the `(R1)`/`(R3)`/`(R4)`/`(S1)`/`(S2)`/`(S3)` fragment: reduction preserves
typing. -/

mutual
theorem subject_reduction_tm : ∀ {Γ u u' A}, Typed Γ u A → Step u u' → Typed Γ u' A := by
  intro Γ u u' A h hstep
  match u, u', hstep with
  | _, _, .beta (u := u') (v := v') =>
      match h with
      | .app hlam harg =>
        match hlam with
        | .lam hbody =>
          have := subst_tm_typed harg [] rfl hbody
          simpa [Tm.subst0] using this
  | _, _, .etaLam (u := u') =>
      match h with
      | .lam (A := A') hbody =>
        match hbody with
        | .app (A := C') ht hu =>
          match hu with
          | .var hget =>
            have hCA : A' = C' := by simpa using hget
            exact hCA ▸ strengthen_tm (Γ₁ := ([] : List Ty)) (Δ := [A']) u' ht
  | _, _, .etaMu1 (u := u') =>
      match h with
      | .mu (A := A') hc =>
        match hc with
        | .named (A := A'') hu hv =>
          match hu with
          | .var hget =>
            have hCA : A' = neg A'' := by simpa using hget
            have hCA2 : A'' = neg A' := by rw [hCA, Ty.neg_neg]
            exact hCA2 ▸ strengthen_tm (Γ₁ := ([] : List Ty)) (Δ := [A']) u' hv
  | _, _, .etaMu2 (u := u') =>
      match h with
      | .mu (A := A') hc =>
        match hc with
        | .named (A := A'') hu hv =>
          match hv with
          | .var hget =>
            have hCA : A' = A'' := by simpa using hget
            exact hCA ▸ strengthen_tm (Γ₁ := ([] : List Ty)) (Δ := [A']) u' hu
  | _, _, .lam hs =>
      match h with
      | .lam hbody => exact .lam (subject_reduction_tm hbody hs)
  | _, _, .appL hs =>
      match h with
      | .app ht hu => exact .app (subject_reduction_tm ht hs) hu
  | _, _, .appR hs =>
      match h with
      | .app ht hu => exact .app ht (subject_reduction_tm hu hs)
  | _, _, .muCtx hs =>
      match h with
      | .mu hc => exact .mu (subject_reduction_cmd hc hs)
theorem subject_reduction_cmd : ∀ {Γ c c'}, CmdTyped Γ c → CmdStep c c' → CmdTyped Γ c' := by
  intro Γ c c' h hstep
  match c, c', hstep with
  | _, _, .r3 (c := c') (v := v') =>
      match h with
      | .named (A := A') hmu hv =>
        have hc : CmdTyped (A' :: Γ) c' := Ty.neg_neg A' ▸ mu_inv hmu
        have := subst_cmd_typed hv [] rfl hc
        simpa using this
  | _, _, .r4 (u := u') (c := c') =>
      match h with
      | .named (A := A') hu hmu =>
        have hc : CmdTyped (neg A' :: Γ) c' := mu_inv hmu
        have := subst_cmd_typed hu [] rfl hc
        simpa using this
  | _, _, .namedL hs =>
      match h with
      | .named hu hv => exact .named (subject_reduction_tm hu hs) hv
  | _, _, .namedR hs =>
      match h with
      | .named hu hv => exact .named hu (subject_reduction_tm hv hs)
end

end SymLambdaMu
end NegationInterpretations
