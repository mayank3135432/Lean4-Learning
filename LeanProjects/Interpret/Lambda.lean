import LeanProjects.ARS.utils
import LeanProjects.ARS.ars
/-  e ::= x ∣ λ x . e ∣ e e , {\displaystyle e::=x\mid \lambda x{\text{.}}e\mid e\,e,} -/
inductive Term : Type where
|   var (s : String)
|   func (x : String) (body : Term)
|   apply (t : Term) (s : Term)
deriving Repr

def Term.ToString : Term → String
  | .var x => x
  | .func x e => s!"(λ {x}. {Term.ToString e})"
  | .apply e₁ e₂ => s!"(@ {Term.ToString e₁} {Term.ToString e₂})"

def Tid : Term := .func "x" (.var "x")

def Ttrue : Term := .func "x" (.func "y" (.var "x"))


def Tlgm : Term := .func "x" (.var "y")

#print Tid
#eval Tid.ToString
#eval Ttrue.ToString

-- ==========================================
-- 1. Auxiliary Helpers for Substitution
-- ==========================================

-- Compute the free variables of a Term
def Term.freeVars : Term → List String
  | .var s => [s]
  | .func x body => (freeVars body).filter (· ≠ x)
  | .apply t s => freeVars t ++ freeVars s

#eval Tid.freeVars
#eval Ttrue.freeVars
#eval Tlgm.freeVars

-- Generate a fresh variable not in the forbidden list to avoid capture
def freshVar (forbidden : List String) (base : String) : String :=
  let rec loop (i : Nat) (flist : List String) : String :=
    let candidate := s!"{base}{i}"
    if flist.contains candidate then
      loop (i + 1) (flist.erase candidate)
    else
      candidate
    termination_by flist.length
    decreasing_by grind
  if forbidden.contains base then loop 0 forbidden else base

-- ==========================================
-- 1. Structural Size of a Term
-- ==========================================
@[grind]
def Term.size : Term → Nat
  | .var _ => 1
  | .func _ body => body.size + 1
  | .apply t s => t.size + s.size + 1

-- ==========================================
-- 2. Structurally Recursive Variable Renaming
-- ==========================================
@[grind]
def Term.rename (x y : String) : Term → Term
  | .var s => if s == x then .var y else .var s
  | .apply t s => .apply (rename x y t) (rename x y s)
  | .func z body =>
    if z == x then .func z body  -- Shadowed, stop renaming
    else .func z (rename x y body)

-- ==========================================
-- 3. Proof that Renaming Preserves Size
-- ==========================================
theorem Term.size_rename (x y : String) (t : Term) : (t.rename x y).size = t.size := by
  induction t with
  | var s =>
    simp [rename, size]
    split <;> grind
  | apply t s ih1 ih2 =>
    simp [rename, size, ih1, ih2]
  | func z body ih =>
    simp [rename, size]
    split <;> simp [size, ih]

-- ==========================================
-- 4. Total Capture-Avoiding Substitution (No 'partial def'!)
-- ==========================================
def Term.subst : Term → String → Term → Term
  | .var y, x, u => if y == x then u else .var y
  | .apply t s, x, u => .apply (subst t x u) (subst s x u)
  | .func y body, x, u =>
    if y == x then
      -- x is shadowed by y, so do not substitute inside
      .func y body
    else if (freeVars u).contains y then
      -- Avoid variable capture by renaming y to a fresh variable y'
      let y' := freshVar (freeVars body ++ freeVars u ++ [x]) y
      -- Use rename instead of a nested general substitution
      let body' := body.rename y y'
      .func y' (subst body' x u)
    else
      .func y (subst body x u)
  termination_by t _ _ => t.size
  decreasing_by
    · grind -- t.size < t.size + s.size + 1
    · grind -- s.size < t.size + s.size + 1
    · simp_wf
      -- We must show: body'.size < body.size + 1
      -- We rewrite using our size_rename theorem: body'.size = body.size
      rw [Term.size_rename]
      grind
    · grind -- body.size < body.size + 1



-- ==========================================
-- 2. Single-Step and Multi-Step Beta Reduction
-- ==========================================

-- Single-step Beta-reduction Relation (t →_β t')
inductive Beta : Term → Term → Prop where
  | step (x : String) (body u : Term) :
      Beta (.apply (.func x body) u) (body.subst x u)
  | func (x : String) (t t' : Term) :
      Beta t t' →
      Beta (.func x t) (.func x t')
  | apply_left (t t' s : Term) :
      Beta t t' →
      Beta (.apply t s) (.apply t' s)
  | apply_right (t s s' : Term) :
      Beta s s' →
      Beta (.apply t s) (.apply t s')

-- Multi-step Beta-reduction Relation (Reflexive Transitive Closure of Beta)
inductive BetaStar : Term → Term → Prop where
  | refl (t : Term) : BetaStar t t
  | step (t₁ t₂ t₃ : Term) :
      Beta t₁ t₂ →
      BetaStar t₂ t₃ →
      BetaStar t₁ t₃


-- ==========================================
-- 3. Alpha Conversion and Alpha Equivalence
-- ==========================================

-- Single-step Alpha-conversion Relation (t →_α t')
-- Represents renaming a bound variable to a fresh one that doesn't conflict
inductive Alpha : Term → Term → Prop where
  | step (x : String) (body : Term) (y : String) :
      ¬ (body.freeVars).contains y →
      Alpha (.func x body) (.func y (body.subst x (.var y)))
  | func (x : String) (t t' : Term) :
      Alpha t t' →
      Alpha (.func x t) (.func x t')
  | apply_left (t t' s : Term) :
      Alpha t t' →
      Alpha (.apply t s) (.apply t' s)
  | apply_right (t s s' : Term) :
      Alpha s s' →
      Alpha (.apply t s) (.apply t s')

-- Alpha-equivalence Relation (Equivalence Relation Closure of Alpha)
inductive AlphaEqv : Term → Term → Prop where
  | refl (t : Term) : AlphaEqv t t
  | step (t₁ t₂ : Term) :
      Alpha t₁ t₂ →
      AlphaEqv t₁ t₂
  | symm (t₁ t₂ : Term) :
      AlphaEqv t₁ t₂ →
      AlphaEqv t₂ t₁
  | trans (t₁ t₂ t₃ : Term) :
      AlphaEqv t₁ t₂ →
      AlphaEqv t₂ t₃ →
      AlphaEqv t₁ t₃

--#check Point
-- Point - α, DeicideablEq α


-- structure Loo where

/- #check Loo
#print Loo -/

structure Ooo where
  onef : Nat

#print Ooo

def gg : Ooo := { onef := 2 }
#print gg


inductive noth where


#print noth

--inductive  where

--inductive ctx
