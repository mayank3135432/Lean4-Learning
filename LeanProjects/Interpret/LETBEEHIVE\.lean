import Std.Data.HashMap
open Std (HashMap)


def tN := Nat ⊕ Nat
def gl : tN := Sum.inl 5
def gr : tN := Sum.inr 5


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
deriving DecidableEq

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
      | _, _ => .error "Blegh Errors"
/- def Term.Eval : Term → Env → Except String Val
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

def applyProc : Proc → Val → Except String Val
  | Proc.procedure x body Γ, v => body.Eval (Γ.insert x v)
 -/
end PROC
