import Std.Data.HashMap
import LeanProjects.ARS.ARS

open Std (HashMap)
namespace LET
abbrev Var := String
abbrev Val := Int ⊕ Bool
abbrev Env := HashMap String Val

inductive Term where
  | Const : Int → Term
  | IsZero : Term → Term
  | Cond : Term → Term → Term  → Term
  | Var : Var → Term
  | Diff : Term → Term → Term
  | Let : Var → Term → Term → Term

#check HashMap String
#check HashMap.get
def Term.Eval : Term → Env → Except String Val
  | Const n, Γ => .ok (Sum.inl n)
  | IsZero Ex, Γ =>
    match Ex.Eval Γ with
      | .ok v => if v = Sum.inl 0 then .ok (Sum.inr true) else .ok (Sum.inr false)
      | .error ε => .error ε
  | Cond Ex Ext Exf, Γ =>
    match Ex.Eval Γ with --= Sum.inr true then Ext.Eval Γ else Exf.Eval Γ -- revisit later
      | .ok v =>
        if v = (Sum.inr true) then (Ext.Eval Γ)
        else if v = (Sum.inr false) then (Exf.Eval Γ)
        else .error "v is not a bool"
      | err => err
  | Var x, Γ => if hx : x ∈ Γ then .ok (Γ.get x hx) else .error "Var not in Env"
  | Diff Ex Ey, Γ =>
    match Ex.Eval Γ, Ey.Eval Γ with
      | .ok x, .ok y =>
        match x, y with
          | Sum.inl ix, Sum.inl iy => .ok (Sum.inl (ix - iy))
          | _, _ => .error "Not Int ?"
      | _, _ => .error "stoopid"
  | Let x Ex Body, Γ =>
    match Ex.Eval Γ with
      | .ok v => Body.Eval (Γ.insert x v)
      | err => err



namespace Examples

-- Represents:
-- let y = 0 in
--   if (isZero y) then 42 else (y - 1)
def complexProgram : Term :=
  Term.Let "y" (Term.Const 0) (
    Term.Cond
      (Term.IsZero (Term.Var "y"))
      (Term.Const 42)
      (Term.Diff (Term.Var "y") (Term.Const 1))
  )
#check complexProgram.Eval {}
#eval complexProgram.Eval {}


end Examples

end LET

namespace PROC

abbrev Var := String

inductive Term where
  | Const : Int → Term
  | IsZero : Term → Term
  | Cond : Term → Term → Term  → Term
  | Var : Var → Term
  | Diff : Term → Term → Term
  | Let : Var → Term → Term → Term
  | Func : Var → Term → Term
  | Call : Term → Term → Term
deriving DecidableEq, Repr

def Term.toString : Term → String
  | .Const n      => s!"{n}"
  | .IsZero t     => s!"zero?({t.toString})"
  | .Cond c t e   => s!"if {c.toString} then {t.toString} else {e.toString}"
  | .Var x        => x
  | .Diff a b     => s!"-({a.toString}, {b.toString})"
  | .Let x e body => s!"let {x} = {e.toString} in {body.toString}"
  | .Func x body  => s!"proc ({x}) {body.toString}"
  | .Call f a     => s!"({f.toString} {a.toString})"

instance : ToString Term := ⟨Term.toString⟩

mutual
inductive Val where
  | num : Int → Val
  | bool : Bool → Val
  | proc : Proc → Val
deriving DecidableEq

--abbrev Env := HashMap Var Val
inductive Env where
  | empty
  | extend : Var → Val → Env → Env

inductive Proc where
  | procedure : Var → Term → Env → Proc
deriving DecidableEq
end

def Val.toString : Val → String
  | .num n => s!"{n}"
  | .bool b  => s!"{b}"
  | .proc (.procedure x body Γ) => s!"λ{x}. {body}"
instance : ToString Val := ⟨Val.toString⟩

-- instance Set.Membership : Membership α (Set α) := ⟨fun S a => S a⟩
def Env.has (Γ : Env) (x : Var) : Prop := match Γ with
  | empty => False
  | extend y _ Γ' => x = y ∨ Γ'.has x


instance Env.Membership : Membership Var Env := ⟨fun Γ x => Γ.has x⟩
--instance Env.Membership_decidable {x : Var} {Γ : Env} : Decidable (x ∈ Γ) := sorry

theorem Env.empty_is_empty : ¬ x ∈ empty := by
  intro hx
  exact hx
theorem Env.var_or_env : x ∈ extend y v Γ' → x = y ∨ x ∈ Γ' := by
  intro hx
  cases hx
  · rename_i hx
    exact Or.inl hx
  · rename_i hx
    exact Or.inr hx
instance Env.hasDecidable (Γ : Env) (x : Var) : Decidable (Γ.has x) :=
  match Γ with
    | empty => inferInstanceAs (Decidable False)
    | extend y _ Γ' =>
      have : Decidable (Γ'.has x) := Env.hasDecidable Γ' x -- WTF
      inferInstanceAs (Decidable (x = y ∨ Γ'.has x))

#print Env.empty_is_empty
def Env.lookup (Γ : Env) (x : Var) (hx : x ∈ Γ): Val := match Γ with
  | empty => by grind [Env.empty_is_empty]
  | extend y v Γ' => if hy : y = x then v else Γ'.lookup x (by grind [Env.var_or_env hx])
#print Env.lookup

instance Env.Membership_decidable {x : Var} {Γ : Env} : Decidable (x ∈ Γ) := by
  exact Env.hasDecidable Γ x
/-

partial def Term.Eval : Term → Env → Except String Val
  | Const n, _ => .ok (.num n)
  | IsZero Ex, Γ =>
    match Ex.Eval Γ with
      | .ok v => if v = (.num 0) then .ok (.bool true) else .ok (.bool false)
      | err => err
  | Cond t₀ t₁ t₂, Γ =>
    match t₀.Eval Γ with
      | .ok v =>
        if v = (.bool true) then t₁.Eval Γ
        else if v = (.bool false) then t₂.Eval Γ
        else Except.error "Not a Bool"
      | err => err
  | Var x, Γ => if hx : x ∈ Γ then .ok (Γ.lookup x hx) else .error "not in Env"
  | Diff Ex Ey, Γ =>
    match Ex.Eval Γ, Ey.Eval Γ with
      | .ok (.num x), .ok (.num y) => .ok (.num (x - y))
      | _, _ => .error "you dummy"
  | Let x Ex Body, Γ =>
    match Ex.Eval Γ with
      | .ok v => Body.Eval (Γ.extend x v)
      | err => err
  | Func x Body, Γ => .ok (.proc (Proc.procedure x Body Γ))
  | Call Foo Obj, Γ =>
    match Foo.Eval Γ, Obj.Eval Γ with
      | .ok foo, .ok v =>
        match foo with
          | .proc (Proc.procedure x body Γ') =>
            body.Eval (Γ'.extend x v)
          | _ => .error "Not a Func"
      | _, _ => .error "Blegh Errors" -/



def Term.Eval : Term → Env → Nat→ Except String Val
  | Const n, _, _ => .ok (.num n)
  | IsZero Ex, Γ, f =>
    match Ex.Eval Γ f with
      | .ok v => if v = (.num 0) then .ok (.bool true) else .ok (.bool false)
      | err => err
  | Cond t₀ t₁ t₂, Γ, (Nat.succ f) =>
    match t₀.Eval Γ f with
      | .ok v =>
        if v = (.bool true) then t₁.Eval Γ f
        else if v = (.bool false) then t₂.Eval Γ f
        else Except.error "Not a Bool"
      | err => err
  | Var x, Γ, _ => if hx : x ∈ Γ then .ok (Γ.lookup x hx) else .error "not in Env"
  | Diff Ex Ey, Γ, (Nat.succ f) =>
    match Ex.Eval Γ f, Ey.Eval Γ f with
      | .ok (.num x), .ok (.num y) => .ok (.num (x - y))
      | _, _ => .error "you dummy"
  | Let x Ex Body, Γ, (Nat.succ f) =>
    match Ex.Eval Γ f with
      | .ok v => Body.Eval (Γ.extend x v) f
      | err => err
  | Func x Body, Γ, _ => .ok (.proc (Proc.procedure x Body Γ))
  | Call Foo Obj, Γ, (Nat.succ f) =>
    match Foo.Eval Γ f, Obj.Eval Γ f with
      | .ok foo, .ok v =>
        match foo with
          | .proc (Proc.procedure x body Γ') =>
            body.Eval (Γ'.extend x v) f
          | _ => .error "Not a Func"
      | _, _ => .error "Blegh Errors"
  | _, _, _ => .error "Out of Fuel"

inductive EvalR : Term → Env → Val → Prop where
  | Constant : EvalR (.Const n) Γ (.num n)
  | Iszero : EvalR z Γ (.num 0) → EvalR (.IsZero z) Γ (.bool true)
  | IsNotzero : EvalR z Γ v → v ≠ .num 0 → EvalR (.IsZero z) Γ (.bool false)
  | ConditionalTrue : EvalR t₁ Γ (.bool true) → EvalR t₂ Γ v → EvalR (.Cond t₁ t₂ t₃) Γ v
  | ConditionalFalse : EvalR t₁ Γ (.bool false) → EvalR t₃ Γ v → EvalR (.Cond t₁ t₂ t₃) Γ v
  | Variable (hx : x ∈ Γ) : EvalR (.Var x) Γ (Γ.lookup x hx)
  | Diff {Ex Ey : Term} : EvalR Ex Γ (.num x) → EvalR Ey Γ (.num y) → EvalR (.Diff Ex Ey) Γ (.num (x - y))
  | LetVar {Ex Body : Term} : EvalR Ex Γ v → EvalR Body (Γ.extend x v) w → EvalR (.Let x Ex Body) Γ w
  | Function {Body : Term} : EvalR (.Func x Body) Γ (.proc (.procedure x Body Γ))
  | CallFunc {Foo body Obj : Term} : EvalR Foo Γ (.proc (.procedure x body Γ')) →
     EvalR Obj Γ v → EvalR body (Γ'.extend x v) w → EvalR (.Call Foo Obj) Γ w

/-
theorem EvalCorrectFor : EvalR t Γ v → t.Eval Γ = .ok v := by
  induction t with
    | Const n =>
      cases v
      ·
        sorry  -/

theorem helpEvalCorrectFor'' : t.Eval Γ f = .ok v → EvalR t Γ v := by
  fun_induction Term.Eval generalizing v
  · rename_i n Γ f
    simp
    intro h
    rw [←h]
    exact @EvalR.Constant n Γ
  · rename_i Ex Γ f h ih
    simp
    intro hv
    rw [← hv]
    exact EvalR.Iszero (@ih (.num 0) h)
  · rename_i Ex Γ f w hx h ih
    simp
    intro hv
    rw [← hv]
    have := @ih w hx
    exact EvalR.IsNotzero this h
  · rename_i Ex Γ f x ih
    exact fun h => False.elim (x v h)
  · rename_i t₀ t₁ t₂ Γ f h ih₁ ih₂
    intro hv
    apply EvalR.ConditionalTrue (by grind) (by grind)
  · rename_i t₀ t₁ t₂ Γ f x h ih₁ ih₂
    intro hv
    apply EvalR.ConditionalFalse (by grind) (by grind)
  · grind
  · grind
  · grind [EvalR]
  · grind [EvalR]
  · grind [EvalR]
  · grind [EvalR]
  · grind [EvalR]
  · grind [EvalR]
  · grind [EvalR]
  · grind [EvalR]
  · grind [EvalR]
  · grind [EvalR]
  · grind [EvalR]

theorem helpEvalCorrectFor : t.Eval Γ f = .ok v → EvalR t Γ v := by
  fun_induction Term.Eval generalizing v
  all_goals grind [EvalR]



theorem EvalCorrectFor : t.Eval Γ f = .ok v → EvalR t Γ v := by
  fun_induction Term.Eval generalizing v <;> grind [EvalR]


/-
theorem EvalCorrectFor' : EvalR t Γ v → ∃ f, t.Eval Γ f = .ok v := by
  intro hRe
  induction hRe
  · rename_i n Γ'
    refine ⟨0, ?_⟩
    simp [Term.Eval]
  · rename_i z Γ' a aih
    rcases aih with ⟨f, hif⟩
    refine ⟨f, ?_⟩
    grind [Term.Eval]
 -/



namespace Examples

-- Represents:
-- let y = 0 in
--   if (isZero y) then 42 else (y - 1)
def complexProgram : Term :=
  Term.Let "y" (Term.Const 0) (
    Term.Cond
      (Term.IsZero (Term.Var "y"))
      (Term.Const 42)
      (Term.Diff (Term.Var "y") (Term.Const 1))
  )
#eval complexProgram.Eval .empty 100

def ppp : Term :=
  Term.Let "min2" (Term.Func "in" (.Diff (.Var "in") (.Const 2))) (
    Term.Cond
      (Term.IsZero (Term.Call (.Var "min2") (.Const 8)))
      (Term.Const 42)
      (Term.Call (.Var "min2") (.Const 8))
  )
#eval ppp.Eval .empty 4


def eee : Term :=
  Term.Let "min2" (Term.Func "in" (.Diff (.Var "in") (.Const 2))) (
    Term.Cond
      (Term.IsZero (Term.Call (.Var "min3") (.Const 8)))
      (Term.Const 42)
      (Term.Call (.Var "min2") (.Const 8))
  )
#eval eee.Eval .empty 3
end Examples

end PROC
