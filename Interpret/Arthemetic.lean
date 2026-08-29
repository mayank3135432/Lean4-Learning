import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Sort


namespace TrialOption
def dd : Option Nat := some 4
#eval dd.get (by grind [dd])
end TrialOption




@[grind]
inductive Term : Type where
|   true
|   false
|   Zero
|   Succ : Term → Term
|   Pred : Term → Term
|   isZero : Term → Term
|   Cond : Term → Term → Term → Term
deriving Repr, DecidableEq, BEq
#check 0 - 1
#check Nat.pred 0
#eval Nat.pred 0
#eval 0 - 1

@[grind, simp]
def Term.size (t : Term) : Nat :=
    match t with
    |   .true => 1
    |   .false => 1
    |   .Zero => 1
    |   .Succ t' => 1 + t'.size
    |   .Pred t' => 1 + t'.size
    |   .isZero t' => 1 + t'.size
    |   .Cond t₁ t₂ t₃ => 1 + t₁.size + t₂.size + t₃.size

@[grind, simp]
def Term.depth (t : Term) : Nat :=
    match t with
    |   .true => 1
    |   .false => 1
    |   .Zero => 1
    |   .Succ t' => 1 + t'.depth
    |   .Pred t' => 1 + t'.depth
    |   .isZero t' => 1 + t'.depth
    |   .Cond t₁ t₂ t₃ => 1 + Nat.max t₁.depth (Nat.max t₂.depth t₃.depth)


#check Nat.max

@[grind, simp]
def Term.Consts (t : Term) : Finset Term :=
    match t with
    |   .true => {.true}
    |   .false => {.false}
    |   .Zero => {.Zero}
    |   .Succ t' => t'.Consts
    |   .Pred t' => t'.Consts
    |   .isZero t' => t'.Consts
    |   .Cond t₁ t₂ t₃ => t₁.Consts ∪ t₂.Consts ∪ t₃.Consts

@[grind, simp]
def Term.subterm_Of (r : Term) (s : Term) : Prop := -- r ⊂ s
    match s with
    |   .true => False
    |   .false => False
    |   .Zero => False
    |   .Succ subs => r = subs ∨ r.subterm_Of subs
    |   .Pred subs => r = subs ∨ r.subterm_Of subs
    |   .isZero subs => r = subs ∨ r.subterm_Of subs
    |   .Cond ta tb tc => r = ta ∨ r = tb ∨ r = tc ∨
            r.subterm_Of ta ∨ r.subterm_Of tb ∨ r.subterm_Of tc


@[grind, simp]
def Term.direct_subterm_Of (r : Term) (s : Term) : Prop := -- r ⊂ s
    match s with
    |   .true => False
    |   .false => False
    |   .Zero => False
    |   .Succ subs => r = subs
    |   .Pred subs => r = subs
    |   .isZero subs => r = subs
    |   .Cond ta tb tc => r = ta ∨ r = tb ∨ r = tc
-- Synthesize the Decidable instance in one line
/-
instance instDecidableSubterm_Of (r s : Term) : Decidable (r.subterm_Of s) :=
    match s with
    |   .true => isFalse (fun h => h)
    |   .false => isFalse (fun h => h)
    |   .Zero => isFalse (fun h => h)
    |   .Succ subs => have : Decidable (r.subterm_Of subs) := instDecidableSubterm_Of r subs inferInstance -/

    --induction s <;> (unfold Term.subterm_Of; infer_instance)

#check Finset.card
-- ↦
/--
3.3.3 Lemma
The number of distinct constants in a term t is no greater than the size of t (i.e., |Consts(t)| ≤ size(t)).
-/
lemma lem1 (t : Term) : t.Consts.card ≤ t.size := by
    induction t <;> grind

/--
3.3.4 Theorem [Principles of Induction on Terms]
Suppose P is a predicate on terms.
Induction on depth:
If, for each term s,
given P(r) for all r such thatdepth(r) < depth(s)
we can show P(s),
then P(s) holds for all s.
-/
-- specialize h a.Succ

theorem Term.depth_Induction (P : Term → Prop) :
    (∀ s : Term, (∀ r : Term, r.depth < s.depth → P r) → P s) → ∀ s : Term, P s := by
    intro h t
    --have ht := h t
    have h_depth (number : Nat) : ∀ s : Term, s.depth = number → P s := by
        intro st ss
        apply Nat.strong_induction_on (p := fun n => ∀ s, s.depth = n → P s) number
        · intro num hind is his
          apply h
          grind
        · grind
    grind
/- Induction on size:
If, for each term s,
given P(r) for all r such thatsize(r) < size(s)
we can show P(s),
then P(s) holds for all s. -/
theorem Term.size_Induction (P : Term → Prop) :
    (∀ s : Term, (∀ r : Term, r.size < s.size → P r) → P s) → ∀ s : Term, P s := by
    intro h t
    have h_depth (number : Nat) : ∀ s : Term, s.size = number → P s := by
        intro st ss
        apply Nat.strong_induction_on (p := fun n => ∀ s, s.size = n → P s) number <;> grind
    grind


/- Structural induction:
If, for each term s,
given P(r) for all immediate subterms r of s
we can show P(s),
then P(s) holds for all s. -/
theorem Term.structural_Induction (P : Term → Prop) :
    (∀ s : Term, (∀ r : Term, r.direct_subterm_Of s → P r) → P s) → ∀ s : Term, P s := by
    intro h t
    induction t with
    |   true => grind
    |   false => grind
    |   Zero => grind
    |   Succ a a_ih =>
            specialize h a.Succ
            grind
    |   Pred a a_ih => grind
    |   isZero a a_ih => grind
    |   Cond a₁ a₂ a₃ ha₁ ha₂ ha₃ =>
            specialize h (a₁.Cond a₂ a₃)
            grind


namespace BoolsBeehive


@[grind]
inductive BoolTerm : Type where
|   true
|   false
|   And : BoolTerm → BoolTerm → BoolTerm
|   Or : BoolTerm → BoolTerm → BoolTerm
|   Cond : BoolTerm → BoolTerm → BoolTerm → BoolTerm
deriving Repr, DecidableEq, BEq

def eval (t : BoolTerm) : Bool :=
    match t with
    |   .true => true
    |   .false => false
    |   .And t₁ t₂ => (eval t₁) ∧ (eval t₂)
    |   .Or t₁ t₂ => (eval t₁) ∨ (eval t₂)
    |   .Cond t₁ t₂ t₃ => if eval t₁ then eval t₂ else eval t₃
    /- match t₁ with
        |   .true => eval t₁
        |   .false => eval t₂
        |   .Cond s₁ s₂ s₃ =>  -/

--#eval 5 / 0
namespace examples
-- Base Constants
def bTrue : BoolTerm := .true
def bFalse : BoolTerm := .false

-- Simple Logical Connectives
-- Represents: true ∧ false
def bAndSimple : BoolTerm := .And .true .false

-- Represents: true ∨ false
def bOrSimple : BoolTerm := .Or .true .false

-- Nested Logical Operations
-- Represents: (true ∨ false) ∧ (false ∨ true)
def bNested : BoolTerm :=
  .And (.Or .true .false) (.Or .false .true)

-- Conditionals (if-then-else)
-- Represents: if true then false else true
def bCondSimple : BoolTerm :=
  .Cond .true .false .true

-- Represents: if (true ∧ false) then (true ∨ false) else false
def bCondNested : BoolTerm :=
  .Cond bAndSimple bOrSimple .false

#eval eval bTrue
#eval eval bCondSimple
#eval eval bCondNested

end examples

--def derives


end BoolsBeehive

/- let rec isnumericval t = match t with
TmZero(_) → true
| TmSucc(_,t1) → isnumericval t1
| _ → false -/
@[grind, simp]
def Term.isNumericVal (t : Term) : Bool := match t with
|   .Zero => Bool.true
|   .Succ t'  => t'.isNumericVal
|   _ => Bool.false

@[grind, simp]
def Term.isVal (t : Term) : Prop := match t with
|   .true => Bool.true
|   .false => Bool.true
|   _ => t.isNumericVal



@[grind, simp]
def Term.NumEval (t : Term) (ht : t.isNumericVal) : Nat := match t with
|   .Zero => 0
|   .Succ t' => 1 + t'.NumEval (by grind)
-- ok i did NOT expact Lean4 to prove totality


instance : Add (Option (Nat ⊕ Bool)) where
    add := fun x y => match x, y with
    |   some (.inl n1), some (.inl n2) => some (.inl (n1 + n2))
    |   some (.inr t1), some (.inr t2) => some (.inr (t1 || t2))
    |   _, _ => none

instance : Sub (Option (Nat ⊕ Bool)) where
    sub := fun x y => match x, y with
    |   some (.inl n1), some (.inl n2) => some (.inl (n1 - n2))
    |   some (.inr t1), some (.inr t2) => some (.inr (t1 || ¬ t2))
    |   _, _ => none


namespace OptionNatBoolAdd
def Sum.add (x y : Option (Nat ⊕ Bool)) : Option (Nat ⊕ Bool) :=
    match x, y with
    |   some (.inl n1), some (.inl n2) => some (.inl (n1 + n2))
    |   some (.inr t1), some (.inr t2) => some (.inr (t1 || t2))
    |   _, _ => none
-- Register the Add instance to enable the `+` syntax


#eval some (@Sum.inl Nat Bool 3) + some (@Sum.inl Nat Bool 3)
#eval some (@Sum.inl Nat Bool 3) + some (@Sum.inr Nat Bool .true)
#eval some (@Sum.inr Nat Bool .false) + some (@Sum.inr Nat Bool .true)
#check some (none : Option Nat)
end OptionNatBoolAdd


/-
TmIf(_,TmTrue(_),t2,t3) →
t2
| TmIf(_,TmFalse(_),t2,t3) →
t3
| TmIf(fi,t1,t2,t3) →
let t1' = eval1 t1 in
TmIf(fi, t1', t2, t3)
| TmSucc(fi,t1) →
let t1' = eval1 t1 in
TmSucc(fi, t1')
| TmPred(_,TmZero(_)) →
TmZero(dummyinfo)
| TmPred(_,TmSucc(_,nv1)) when (isnumericval nv1) →
nv1
| TmPred(fi,t1) →
let t1' = eval1 t1 in
TmPred(fi, t1')
| TmIsZero(_,TmZero(_)) →
TmTrue(dummyinfo)
| TmIsZero(_,TmSucc(_,nv1)) when (isnumericval nv1) →
TmFalse(dummyinfo)
| TmIsZero(fi,t1) →
let t1' = eval1 t1 in
TmIsZero(fi, t1')
| _ →
raise NoRuleApplies
-/
def Term.Eval (t : Term) : Option (Nat ⊕ Bool) := match t with
|   .true => some (Sum.inr Bool.true)
|   .false => some (Sum.inr Bool.false)
|   .Zero => some (Sum.inl 0)
|   .Succ t' => some (Sum.inl 1) + t'.Eval
|   .Pred t' => t'.Eval - some (Sum.inl 1)
|   .isZero t' => @Sum.inr Nat Bool (t'.Eval == some (Sum.inl 0))
|   .Cond t₁ t₂ t₃ =>
    if ht₁some : t₁.Eval.isSome then
        if t₁.Eval.get (by grind) == Sum.inr Bool.true then t₂.Eval
        else if t₁.Eval.get (by grind) == Sum.inr Bool.false then t₃.Eval else none
    else none



namespace Examples
#eval (Term.true).Succ.Eval
#check Term.true
#print Term.true
#check Term.Cond .true .false (.Succ .true)
#print Finset.disjUnion
#eval Term.size (Term.Cond .true .false (.Succ .true))
-- there si an instance of BAD error messaging here.
-- the error says `cannot derive Union (Finset Term)`
-- But the actual issue was with Term not having DecidableEq
#eval Term.Consts (Term.Cond .true .false (.Succ .true))

#eval ({.true, .false} : Finset Term)

-- Base Constants
def tTrue  : Term := .true
def tFalse : Term := .false
def tZero  : Term := .Zero

-- Numbers (church-like encoding of Nat)
def tOne   : Term := .Succ .Zero
def tTwo   : Term := .Succ (.Succ .Zero)
def tThree : Term := .Succ (.Succ (.Succ .Zero))

-- Boolean Tests
-- Represents: isZero(0)
def tTestZero : Term := .isZero .Zero

-- Represents: isZero(1)
def tTestOne  : Term := .isZero tOne

-- Arithmetic Operations
-- Represents: pred(1)
def tPredOne  : Term := .Pred tOne

-- Represents: pred(0)
def tPredZero : Term := .Pred .Zero

-- Conditionals (if-then-else)
-- Represents: if isZero(0) then true else false
def tCondSimple : Term :=
  .Cond (.isZero .Zero) .true .false

-- Represents: if isZero(1) then 1 else pred(2)
def tCondNested : Term :=
  .Cond (.isZero tOne) tOne (.Pred tTwo)

def te2 : Term :=
  .Cond (.isZero tOne) tOne (.Zero)
#eval tCondNested.size
#eval tCondNested.depth

#check Sum
#check Sum.inl
#check Sum.inr
#eval (@Sum.inl Nat Bool 3)
#check (@Sum.inl Nat Bool 3)
#check (@Sum.inl Nat Nat 3)

#eval tCondNested.Eval
#eval tThree
#eval tThree.Eval
#eval te2.Eval
def scar : Term := .Succ (te2)
#eval scar.Eval
#eval te2.Eval
#eval te2.Succ.Eval
#eval (Term.Succ (Term.Cond (.isZero tOne) tOne (.Zero))).Eval
--#eval tCondNested.subterm_Of tTestOne
end Examples
/-
@[grind, simp]
def Term.Reduce (t₁ : Term) (t₂ : Term) : Prop :=
    match t₁, t₂ with
    |   .Cond .true r₂ _, r => r = r₂ -- IfTrue Elim
    |   .Cond .false _ r₃, r => r = r₃
    |   .Cond t r₂ r₃, .Cond t' r₂' r₃' => t.Reduce t' → r₂ = r₂' ∧ r₃ = r₃' -- If Elim
    |   _, _ => False -/

@[grind]
inductive Term.Reduce : Term → Term → Prop
  | EifTrue (r₂ r₃ : Term) :
      Reduce (.Cond .true r₂ r₃) r₂
  | EifFalse (r₁ r₃ : Term) :
      Reduce (.Cond .false r₁ r₃) r₃
  | EifStep (t t' r₂ r₃ : Term) :
      Reduce t t' →
      Reduce (.Cond t r₂ r₃) (.Cond t' r₂ r₃)

/-
example (t : Term) (t' : Term) (t'' : Term) :
    t.Reduce t' → t.Reduce t'' → t' = t'' := by
  intro h₁
  induction h₁

example (t : Term) (t' : Term) (t'' : Term) :
    t.Reduce t' → t.Reduce t'' → t' = t'' := by
  intro h₁
  --induction h₁
  induction h₁ generalizing t''
 -/

theorem DetReduce (t : Term) (t' : Term) (t'' : Term) :
    t.Reduce t' → t.Reduce t'' → t' = t'' := by
  intro h₁
  induction h₁ generalizing t'' with
  | EifTrue r₂ r₃ =>
    intro h₂
    cases h₂ with
    | EifTrue =>
      rfl
    | EifStep _ _ _ _ h_step =>
      cases h_step
  | EifFalse r₁ r₃ =>
    intro h₂
    cases h₂ with
    | EifFalse =>
      rfl
    | EifStep _ _ _ _ h_step =>
      cases h_step
  | EifStep c c' r₂ r₃ h_step ih =>
    intro h₂
    cases h₂ with
    | EifTrue =>
      cases h_step
    | EifFalse =>
      cases h_step
    | EifStep _ c'' _ _ h_step' =>
      -- Both took an EifStep on the condition: apply IH
      have hc : c' = c'' := ih c'' h_step'
      rw [hc]

example (t : Term) (t' : Term) (t'' : Term) :
    t.Reduce t' → t.Reduce t'' → t' = t'' := by
  intro h₁ h₂
  --have := Term.structural_Induction
  apply Term.structural_Induction
  unfold Term.direct_subterm_Of
  intro s hr
  specialize hr s
  sorry

/-
theorem Term.structural_Induction' (P : Term → Prop) :
    (∀ s : Term, (∀ r : Term, s.Reduce r → P r) → P s) → ∀ s : Term, P s := by
    intro h t

    induction t with
    |   true => grind
    |   false => grind
    |   Zero => grind
    |   Succ a a_ih =>
            specialize h a.Succ
            grind
    |   Pred a a_ih => grind
    |   isZero a a_ih => grind
    |   Cond a₁ a₂ a₃ ha₁ ha₂ ha₃ =>
            specialize h (a₁.Cond a₂ a₃)
            apply h
            intro r hj

            cases hj
            grind
            grind
 -/
