import LeanProjects.ARS.ARS

namespace System_dne
/-! ## Values

> "Assume given an infinite set V of variables".
A variable is a de Bruijn index:
brthe number of binders between its occurrence and its binder.  Values of the
calculus (normal forms) are defined in `Semantics`. -/

/-- A variable: a de Bruijn index. -/
abbrev Var := Nat
/-- The variable of the innermost binder (index `0`). `match_pattern`: usable in patterns. -/
@[match_pattern]
abbrev Var.first : Var := Nat.zero
/-- The variable one binder further out (`n + 1`). -/
@[match_pattern]
abbrev Var.next (n : Var) : Var := Nat.succ n
/-- Inverse of `next` (`pred`); `prev first = first`. -/
abbrev Var.prev (n : Var) : Var := Nat.pred n
/-- `next` never gives `first`. -/
theorem Var.next_ne_first (n : Var) : Var.next n ≠ Var.first := Nat.succ_ne_zero n
/-- `next` is injective. -/
theorem Var.next_inj {m n : Var} (h : Var.next m = Var.next n) : m = n := Nat.succ.inj h


@[grind]
inductive type where
  | atom : Nat → type
  | bot
  | neg : type → type
  | tyFunc (tinput : type) (toutput : type) : type
deriving DecidableEq, Repr


@[grind]
inductive Term where
|   var (v : Var)
|   app (M N : Term)
|   lam (M : Term)
deriving DecidableEq, Repr

@[grind]
def Term.toString : Term → String
  | var n   => s!"#{n}"
  | app M N => s!"({M.toString} {N.toString})"
  | lam M   => s!"(λ. {M.toString})"
instance : ToString Term := ⟨Term.toString⟩

def type.toString : type → String
  | .atom n => s!"P{n}"
  | .bot => "⊥"
  | .neg P => s!"¬({P.toString})"
  | .tyFunc P Q => s!"({P.toString} → {Q.toString})"
instance : ToString type := ⟨type.toString⟩





@[grind]
abbrev Ctx := List type
/-
@[grind]
def Term.istype (t : Term) (Γ : Ctx) : Except String type := match t with
|   .var V =>
        match Γ[V]? with
        |   none => .error "ERROR: Non existent variable"
        |   some x => .ok x
|   .app M N =>
        match M.istype Γ, N.istype Γ with
        | .ok τM, .ok τN => match τM with
          | .tyFunc ti to => if ti = τN then .ok to else .error "Incompatible Input"
          | _ => .error "NOT a FUNCTION"
        | _, _ => .error "VARIOUS CRAP"
|   .lam τ M =>
        let Γ' := τ :: Γ
        match M.istype Γ' with
        | .error msg => .error msg
        | .ok τM => .ok (.tyFunc τ τM)
 -/
-- abbrev Sequent := List type × type -- Γ ⊢ P

inductive typed : Ctx → Term → type → Prop where
  | varia {v : Var} {Γ : Ctx} {ty  : type} : Γ[v]? = some ty → typed Γ (.var v) ty
  | arrowinto {Γ : Ctx} {A B : type} {u : Term} : typed (A :: Γ) u B → typed Γ (.lam u) (.tyFunc A B)
  | negintro {Γ : Ctx} {A : type} {u : Term} : typed (A :: Γ) u .bot → typed Γ (.lam u) (.neg A)
  | arrowelim {Γ : Ctx} {A B : type} {t u : Term} : typed Γ t (.tyFunc A B) → typed Γ u A → typed Γ (t.app u) B
  | negelim {Γ : Ctx} {A : type} {t u : Term} : typed Γ t (.neg A) → typed Γ u A → typed Γ (t.app u) .bot
  | dneg {Γ : Ctx} {u : Term} {A : type} : typed Γ u A.neg.neg → typed Γ u A

theorem absurdity : typed (A.neg :: Γ) u .bot → typed Γ (.lam u) A := by
  have ht₁ := @typed.negintro Γ A.neg
  have ht₂ := @typed.dneg Γ (Term.lam u) A
  have h : typed (A.neg :: Γ) u type.bot → typed Γ (Term.lam u) A :=
    fun t => ht₂ (ht₁ t)
  exact h
/-
theorem funced : typed (A.neg :: Γ) x A → typed Γ (.lam ((Term.var 0).app x)) A := by
  intro hx
  have ht₁ := @typed.arrowintro Γ
 -/

end System_dne
