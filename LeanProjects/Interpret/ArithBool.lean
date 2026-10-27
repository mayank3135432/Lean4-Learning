namespace ArithBoolBasic
inductive aexp : Type where
  | anum (n : Nat)
  | aplus (a1 a2 : aexp)
  | aminus (a1 a2 : aexp)
  | amult (a1 a2 : aexp)
inductive bexp : Type where
  | btrue
  | bfalse
  | beq (a1 a2 : aexp)
  | bneq (a1 a2 : aexp)
  | ble (a1 a2 : aexp)
  | bgt (a1 a2 : aexp)
  | bnot (b : bexp)
  | band (b1 b2 : bexp)

namespace Notation
/-! ### Concrete syntax: `[AB | ...]`

Arithmetic: numerals, `+`, `-` (left-assoc, prec 65), `*` (left-assoc,
prec 70), parentheses. Boolean: `true`, `false`, `=`, `≠`/`!=`, `≤`/`<=`,
`>` (prec 50), `¬`/`!` (prefix, prec 40), `&&` (right-assoc, prec 35),
parentheses. `true`/`false`/`AB` are non-reserved, so they stay ordinary
identifiers outside this notation. -/

declare_syntax_cat ab_aexp
declare_syntax_cat ab_bexp (behavior := both)

syntax num : ab_aexp
syntax "(" ab_aexp ")" : ab_aexp
syntax:65 ab_aexp:65 " + " ab_aexp:66 : ab_aexp
syntax:65 ab_aexp:65 " - " ab_aexp:66 : ab_aexp
syntax:70 ab_aexp:70 " * " ab_aexp:71 : ab_aexp
-- ≠
syntax &"true" : ab_bexp
syntax &"false" : ab_bexp
syntax "(" ab_bexp ")" : ab_bexp
syntax:50 ab_aexp " = " ab_aexp : ab_bexp
syntax:50 ab_aexp " ≠ " ab_aexp : ab_bexp
syntax:50 ab_aexp " != " ab_aexp : ab_bexp
syntax:50 ab_aexp " ≤ " ab_aexp : ab_bexp
syntax:50 ab_aexp " <= " ab_aexp : ab_bexp
syntax:50 ab_aexp " > " ab_aexp : ab_bexp
syntax:40 "¬" ab_bexp:40 : ab_bexp
syntax:40 "!" ab_bexp:40 : ab_bexp
syntax:35 ab_bexp:36 " && " ab_bexp:35 : ab_bexp

syntax "[" &"AB" " | " ab_aexp "]" : term
syntax "[" &"AB" " | " ab_bexp "]" : term

-- internal: elaborate one category each, so patterns are unambiguous
syntax "ab_a%[" ab_aexp "]" : term
syntax "ab_b%[" ab_bexp "]" : term

macro_rules
  | `([AB | $a:ab_aexp]) => `(ab_a%[$a])
  | `([AB | $b:ab_bexp]) => `(ab_b%[$b])

macro_rules
  | `(ab_a%[$n:num]) => `(aexp.anum $n)
  | `(ab_a%[($a:ab_aexp)]) => `(ab_a%[$a])
  | `(ab_a%[$a:ab_aexp + $b:ab_aexp]) => `(aexp.aplus ab_a%[$a] ab_a%[$b])
  | `(ab_a%[$a:ab_aexp - $b:ab_aexp]) => `(aexp.aminus ab_a%[$a] ab_a%[$b])
  | `(ab_a%[$a:ab_aexp * $b:ab_aexp]) => `(aexp.amult ab_a%[$a] ab_a%[$b])

macro_rules
  | `(ab_b%[true]) => `(bexp.btrue)
  | `(ab_b%[false]) => `(bexp.bfalse)
  | `(ab_b%[($b:ab_bexp)]) => `(ab_b%[$b])
  | `(ab_b%[$a:ab_aexp = $b:ab_aexp]) => `(bexp.beq ab_a%[$a] ab_a%[$b])
  | `(ab_b%[$a:ab_aexp ≠ $b:ab_aexp]) => `(bexp.bneq ab_a%[$a] ab_a%[$b])
  | `(ab_b%[$a:ab_aexp != $b:ab_aexp]) => `(bexp.bneq ab_a%[$a] ab_a%[$b])
  | `(ab_b%[$a:ab_aexp ≤ $b:ab_aexp]) => `(bexp.ble ab_a%[$a] ab_a%[$b])
  | `(ab_b%[$a:ab_aexp <= $b:ab_aexp]) => `(bexp.ble ab_a%[$a] ab_a%[$b])
  | `(ab_b%[$a:ab_aexp > $b:ab_aexp]) => `(bexp.bgt ab_a%[$a] ab_a%[$b])
  | `(ab_b%[¬ $b:ab_bexp]) => `(bexp.bnot ab_b%[$b])
  | `(ab_b%[! $b:ab_bexp]) => `(bexp.bnot ab_b%[$b])
  | `(ab_b%[$a:ab_bexp && $b:ab_bexp]) => `(bexp.band ab_b%[$a] ab_b%[$b])

-- sanity checks
example : [AB | 1 = 5] = bexp.beq (aexp.anum 1) (aexp.anum 5) := rfl
example : [AB | 1 + 2 * 3] = aexp.aplus (aexp.anum 1) (aexp.amult (aexp.anum 2) (aexp.anum 3)) := rfl
example : [AB | 5 - 2 - 1] = aexp.aminus (aexp.aminus (aexp.anum 5) (aexp.anum 2)) (aexp.anum 1) := rfl
example : [AB | (1 + 2) * 3] = aexp.amult (aexp.aplus (aexp.anum 1) (aexp.anum 2)) (aexp.anum 3) := rfl
example : [AB | ¬ 1 ≤ 2 && true] =
    bexp.band (bexp.bnot (bexp.ble (aexp.anum 1) (aexp.anum 2))) bexp.btrue := rfl
example : [AB | !(1 != 2 && false) && 3 > 2] =
    bexp.band (bexp.bnot (bexp.band (bexp.bneq (aexp.anum 1) (aexp.anum 2)) bexp.bfalse))
      (bexp.bgt (aexp.anum 3) (aexp.anum 2)) := rfl
-- `true`, `false`, `AB` are still usable as ordinary identifiers
example : (true && !false) = true := rfl
example : (fun AB : Nat => [AB]) 1 = [1] := rfl

end Notation


def aexp.Eval : aexp → Nat
  | aexp.anum n => n
  | aexp.aplus nexp₁ nexp₂ => nexp₁.Eval + nexp₂.Eval
  | aexp.aminus nexp₁ nexp₂ => nexp₁.Eval - nexp₂.Eval
  | aexp.amult nexp₁ nexp₂ => nexp₁.Eval * nexp₂.Eval

def bexp.Eval : bexp → Bool
  | .btrue => true
  | .bfalse => false
  | .beq x₁ x₂ => x₁.Eval = x₂.Eval
  | .bneq x₁ x₂ => x₁.Eval ≠ x₂.Eval
  | .ble x₁ x₂ => x₁.Eval ≤ x₂.Eval
  | .bgt x₁ x₂ => x₁.Eval > x₂.Eval
  | .bnot b => ¬ b.Eval
  | .band b₁ b₂ => b₁.Eval ∧ b₂.Eval

def aexp.Optimise : aexp → aexp
  | .anum n => .anum n
  | .aplus (.anum 0) x => x.Optimise
  | .aplus x₁ x₂ => .aplus x₁.Optimise x₂.Optimise
  | .aminus x₁ x₂ => .aminus x₁.Optimise x₂.Optimise
  | .amult (.anum 0) x => .anum 0
  | .amult x₁ x₂ => .amult x₁.Optimise x₂.Optimise


theorem optimise_pererve : ∀ x : aexp, x.Eval = x.Optimise.Eval := by
  intro x
  fun_induction aexp.Optimise
  · simp
  · simp only [aexp.Eval, Nat.zero_add, *]
  · simp [aexp.Eval, *]
  · simp [aexp.Eval, *]
  · simp [aexp.Eval, *]
  · simp [aexp.Eval, *]

#print optimise_pererve


/-
inductive aexp.EvalRel : aexp → Nat → Prop where
  | -/

end ArithBoolBasic
