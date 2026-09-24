import LeanProjects.Real_Analysis.Algebra.OrderedField

/-!
# A verified normaliser for ordered-field expressions

This file is the logical core of our home-made `oring` and `olinarith` tactics
(see `Tactics.lean`).  It works by *reflection*:

* `RExpr` is a syntax tree of field expressions over numbered atoms;
* `RExpr.denote xs e` interprets it in any `OrderedField α`, atoms read from `xs`;
* `RExpr.norm e` computes a polynomial normal form with rational coefficients;
* `norm_sound` proves `denote xs e = denP xs (norm e)`.

Hence `norm e₁ = norm e₂` (checked by evaluation) implies `denote e₁ = denote e₂`.
Rational coefficients are our own tiny type `QC` (numerator / positive denominator,
kept in lowest terms); it is only used as data inside the normaliser.
-/

namespace RealAnalysis
namespace Tac

section Aux
variable {α : Type} [OrderedField α]

/-! ### Auxiliary field lemmas -/

theorem sub_eq_sub_iff {a b c d : α} : a - b = c - d ↔ a + d = c + b := by
  constructor
  · intro h
    rw [← sub_add_cancel a b, h, add_right_comm, sub_add_cancel]
  · intro h
    rw [eq_sub_iff_add_eq]
    show a + -b + d = c
    rw [add_right_comm, h, add_neg_cancel_right]

theorem div_add_div' (a c : α) {b d : α} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b + c / d = (a * d + c * b) / (b * d) := by
  rw [eq_div_iff (mul_ne_zero hb hd), add_mul]
  have e1 : a / b * (b * d) = a * d := by rw [← mul_assoc, div_mul_cancel _ hb]
  have e2 : c / d * (b * d) = c * b := by rw [mul_comm b d, ← mul_assoc, div_mul_cancel _ hd]
  rw [e1, e2]

theorem div_mul_div' (a b c d : α) : (a / b) * (c / d) = (a * c) / (b * d) := by
  simp only [div_eq_mul_inv, mul_inv_rev]
  rw [mul_assoc, mul_assoc, mul_left_comm b⁻¹ c]

theorem div_eq_div_iff' {a b c d : α} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b = c / d ↔ a * d = c * b := by
  rw [eq_div_iff hd, div_mul_eq_mul_div, div_eq_iff hb]

/-! ### Casting integers -/

/-- The canonical map `ℤ → α`. -/
def intCast (z : Int) : α := ((z.toNat : Nat) : α) - (((-z).toNat : Nat) : α)

theorem intCast_natSub (a b : Nat) : (intCast ((a : Int) - (b : Int)) : α) = (a : α) - (b : α) := by
  unfold intCast
  rw [sub_eq_sub_iff, ← natCast_add, ← natCast_add, natCast_inj]
  omega

theorem intCast_eq (z : Int) :
    (intCast z : α) = intCast ((z.toNat : Int) - ((-z).toNat : Int)) := by
  congr 1; omega

theorem intCast_natCast (n : Nat) : (intCast (n : Int) : α) = (n : α) := by
  have : ((n : Int)) = (n : Int) - ((0 : Nat) : Int) := by omega
  rw [this, intCast_natSub, natCast_zero, sub_zero]

theorem intCast_zero : (intCast 0 : α) = 0 := intCast_natCast 0

theorem intCast_one : (intCast 1 : α) = 1 := intCast_natCast 1

theorem intCast_add (z w : Int) : (intCast (z + w) : α) = intCast z + intCast w := by
  have h : z + w = (((z.toNat + w.toNat : Nat) : Int) - (((-z).toNat + (-w).toNat : Nat) : Int)) := by
    omega
  rw [h, intCast_natSub, intCast_eq z, intCast_eq w, intCast_natSub, intCast_natSub,
    natCast_add, natCast_add]
  simp only [sub_eq_add_neg, neg_add, add_assoc, add_left_comm]

theorem intCast_neg (z : Int) : (intCast (-z) : α) = -intCast z := by
  have h : -z = (((-z).toNat : Nat) : Int) - ((z.toNat : Nat) : Int) := by omega
  rw [h, intCast_natSub, intCast_eq z, intCast_natSub, neg_sub]

theorem intCast_mul (z w : Int) : (intCast (z * w) : α) = intCast z * intCast w := by
  generalize hp : z.toNat = p
  generalize hq : (-z).toNat = q
  generalize hr : w.toNat = r
  generalize hs : (-w).toNat = s
  have hz : z = (p : Int) - (q : Int) := by omega
  have hw : w = (r : Int) - (s : Int) := by omega
  have h : z * w = (((p * r + q * s : Nat) : Int) - ((p * s + q * r : Nat) : Int)) := by
    rw [hz, hw]; simp only [Int.sub_mul, Int.mul_sub, Int.natCast_add, Int.natCast_mul]; omega
  rw [h, hz, hw, intCast_natSub, intCast_natSub, intCast_natSub, natCast_add, natCast_add,
    natCast_mul, natCast_mul, natCast_mul, natCast_mul, sub_mul, mul_sub, mul_sub,
    sub_eq_sub_iff]
  simp only [sub_eq_add_neg, add_assoc, add_comm, add_left_comm, add_neg, add_zero]

end Aux

/-! ### Rational coefficients -/

/-- A rational coefficient `num / den` with `den > 0`. -/
structure QC where
  num : Int
  den : Nat
  den_pos : 0 < den
deriving DecidableEq

namespace QC

/-- Reduce to lowest terms. -/
def normalize (n : Int) (d : Nat) (h : 0 < d) : QC :=
  ⟨n / ((Nat.gcd n.natAbs d : Nat) : Int), d / Nat.gcd n.natAbs d,
    Nat.div_pos (Nat.gcd_le_right _ h) (Nat.gcd_pos_of_pos_right _ h)⟩

def ofNat (n : Nat) : QC := ⟨n, 1, Nat.one_pos⟩
def zero : QC := ofNat 0
def one : QC := ofNat 1
def add (q r : QC) : QC :=
  normalize (q.num * r.den + r.num * q.den) (q.den * r.den) (Nat.mul_pos q.den_pos r.den_pos)
def mul (q r : QC) : QC :=
  normalize (q.num * r.num) (q.den * r.den) (Nat.mul_pos q.den_pos r.den_pos)
def neg (q : QC) : QC := ⟨-q.num, q.den, q.den_pos⟩
/-- `1 / n` (and `0` when `n = 0`, matching `0⁻¹ = 0`). -/
def invNat (n : Nat) : QC := if h : n = 0 then zero else ⟨1, n, Nat.pos_of_ne_zero h⟩

instance : ToString QC := ⟨fun q => if q.den = 1 then toString q.num else s!"{q.num}/{q.den}"⟩

section
variable {α : Type} [OrderedField α]

/-- Interpretation of a coefficient. -/
def den' (q : QC) : α := intCast q.num / (q.den : α)

theorem den_ne (q : QC) : (q.den : α) ≠ 0 := natCast_ne_zero (Nat.pos_iff_ne_zero.mp q.den_pos)

theorem den_normalize (n : Int) (d : Nat) (h : 0 < d) :
    (den' (normalize n d h) : α) = intCast n / (d : α) := by
  unfold den' normalize
  simp only
  generalize hg : Nat.gcd n.natAbs d = g
  have hgpos : 0 < g := hg ▸ Nat.gcd_pos_of_pos_right _ h
  obtain ⟨k, hk⟩ : (g : Int) ∣ n := Int.ofNat_dvd_left.mpr (hg ▸ Nat.gcd_dvd_left _ _)
  obtain ⟨l, hl⟩ : g ∣ d := hg ▸ Nat.gcd_dvd_right _ _
  have hg0 : (g : Int) ≠ 0 := by omega
  have e1 : n / (g : Int) = k := by rw [hk, Int.mul_ediv_cancel_left _ hg0]
  have e2 : d / g = l := by rw [hl, Nat.mul_div_cancel_left _ hgpos]
  rw [e1, e2]
  have hl0 : l ≠ 0 := by intro h0; rw [h0, Nat.mul_zero] at hl; omega
  rw [div_eq_div_iff' (natCast_ne_zero hl0) (natCast_ne_zero (by omega)), hk, hl,
    intCast_mul, intCast_natCast, natCast_mul, mul_left_comm, mul_assoc]

theorem den_add (q r : QC) : (den' (add q r) : α) = den' q + den' r := by
  unfold add
  rw [den_normalize, den', den', div_add_div' _ _ (den_ne q) (den_ne r), intCast_add,
    intCast_mul, intCast_mul, intCast_natCast, intCast_natCast, natCast_mul]

theorem den_mul (q r : QC) : (den' (mul q r) : α) = den' q * den' r := by
  unfold mul
  rw [den_normalize, den', den', div_mul_div', intCast_mul, natCast_mul]

theorem den_neg (q : QC) : (den' (neg q) : α) = -den' q := by
  unfold neg den'; rw [intCast_neg, neg_div]

theorem den_of_num_zero {q : QC} (h : q.num = 0) : (den' q : α) = 0 := by
  unfold den'; rw [h, intCast_zero, zero_div]

theorem den_ofNat (n : Nat) : (den' (ofNat n) : α) = (n : α) := by
  unfold den' ofNat; simp only; rw [intCast_natCast, natCast_one, div_one]

theorem den_one : (den' one : α) = 1 := den_ofNat 1

theorem den_invNat (n : Nat) : (den' (invNat n) : α) = (n : α)⁻¹ := by
  unfold invNat
  split
  · next h => subst h; show den' (ofNat 0) = _; rw [den_ofNat, natCast_zero, inv_zero]
  · unfold den'; simp only; rw [intCast_one, one_div]

end
end QC

/-! ### Monomials and polynomials -/

/-- A monomial: exponent vector `[e₀, e₁, …]` meaning `x₀^e₀ * x₁^e₁ * ⋯`. -/
abbrev Mono := List Nat
/-- A polynomial: list of (coefficient, monomial). -/
abbrev Poly := List (QC × Mono)

def monoMul : Mono → Mono → Mono
  | [], m => m
  | e :: es, [] => e :: es
  | e :: es, f :: fs => (e + f) :: monoMul es fs

/-- Lexicographic order on (zero-padded) exponent vectors. -/
def monoLt : Mono → Mono → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if a = b then monoLt as bs else false

/-- The exponent vector of the `i`-th atom. -/
def unitMono (i : Nat) : Mono := List.replicate i 0 ++ [1]

/-- Insert one term into a polynomial, merging equal monomials, dropping zeros. -/
def insertTerm (q : QC) (m : Mono) : Poly → Poly
  | [] => if q.num = 0 then [] else [(q, m)]
  | (q', m') :: p =>
    if m = m' then
      (if (QC.add q q').num = 0 then p else (QC.add q q', m) :: p)
    else if monoLt m m' then
      (if q.num = 0 then (q', m') :: p else (q, m) :: (q', m') :: p)
    else (q', m') :: insertTerm q m p

def polyAdd (p q : Poly) : Poly := p.foldr (fun t acc => insertTerm t.1 t.2 acc) q

def mulTerm (c : QC) (m : Mono) (q : Poly) (acc : Poly) : Poly :=
  q.foldr (fun t acc' => insertTerm (QC.mul c t.1) (monoMul m t.2) acc') acc

def polyMul (p q : Poly) : Poly := p.foldr (fun t acc => mulTerm t.1 t.2 q acc) []

def polyNeg (p : Poly) : Poly := p.map (fun t => (QC.neg t.1, t.2))

def polyConst (q : QC) : Poly := if q.num = 0 then [] else [(q, [])]

def polyPow (p : Poly) : Nat → Poly
  | 0 => polyConst QC.one
  | n + 1 => polyMul (polyPow p n) p

/-! ### Expressions -/

/-- Syntax trees of ordered-field expressions. -/
inductive RExpr where
  | atom (i : Nat)
  | num (n : Nat)
  | add (a b : RExpr)
  | mul (a b : RExpr)
  | sub (a b : RExpr)
  | neg (a : RExpr)
  | pow (a : RExpr) (n : Nat)
  | inv (n : Nat)
  | divNum (a : RExpr) (n : Nat)

def RExpr.norm : RExpr → Poly
  | .atom i => [(QC.one, unitMono i)]
  | .num n => polyConst (QC.ofNat n)
  | .add a b => polyAdd a.norm b.norm
  | .mul a b => polyMul a.norm b.norm
  | .sub a b => polyAdd a.norm (polyNeg b.norm)
  | .neg a => polyNeg a.norm
  | .pow a n => polyPow a.norm n
  | .inv n => polyConst (QC.invNat n)
  | .divNum a n => polyMul a.norm (polyConst (QC.invNat n))

section Denote
variable {α : Type} [OrderedField α]

def nthD : List α → Nat → α
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => nthD xs n

def hd : List α → α
  | [] => 0
  | x :: _ => x

def tl : List α → List α
  | [] => []
  | _ :: xs => xs

def denM : List α → Mono → α
  | _, [] => 1
  | xs, e :: es => hd xs ^ e * denM (tl xs) es

def denP (xs : List α) : Poly → α
  | [] => 0
  | t :: p => QC.den' t.1 * denM xs t.2 + denP xs p

def RExpr.denote (xs : List α) : RExpr → α
  | .atom i => nthD xs i
  | .num n => (n : α)
  | .add a b => a.denote xs + b.denote xs
  | .mul a b => a.denote xs * b.denote xs
  | .sub a b => a.denote xs - b.denote xs
  | .neg a => -a.denote xs
  | .pow a n => a.denote xs ^ n
  | .inv n => (n : α)⁻¹
  | .divNum a n => a.denote xs / (n : α)

theorem denM_mul (m₁ m₂ : Mono) (xs : List α) :
    denM xs (monoMul m₁ m₂) = denM xs m₁ * denM xs m₂ := by
  induction m₁ generalizing m₂ xs with
  | nil => simp [monoMul, denM]
  | cons e es ih =>
    cases m₂ with
    | nil => simp [monoMul, denM]
    | cons f fs =>
      simp only [monoMul, denM]
      rw [ih, pow_add]
      simp only [mul_assoc, mul_left_comm (hd xs ^ f)]

theorem denM_unit (i : Nat) (xs : List α) : denM xs (unitMono i) = nthD xs i := by
  induction i generalizing xs with
  | zero => cases xs <;> simp [unitMono, denM, nthD, hd]
  | succ i ih =>
    have : unitMono (i + 1) = 0 :: unitMono i := rfl
    rw [this, denM, pow_zero, one_mul, ih]
    cases xs <;> simp [tl, nthD]

theorem denP_insertTerm (xs : List α) (q : QC) (m : Mono) (p : Poly) :
    denP xs (insertTerm q m p) = QC.den' q * denM xs m + denP xs p := by
  induction p with
  | nil =>
    simp only [insertTerm]
    split
    · next h => simp [denP, QC.den_of_num_zero h]
    · simp [denP]
  | cons t p ih =>
    obtain ⟨q', m'⟩ := t
    simp only [insertTerm]
    split
    · next hm =>
      subst hm
      split
      · next h0 =>
        have : (QC.den' q : α) + QC.den' q' = 0 := by rw [← QC.den_add, QC.den_of_num_zero h0]
        simp only [denP]
        rw [← add_assoc, ← add_mul, this, zero_mul, zero_add]
      · simp only [denP]; rw [QC.den_add, add_mul, add_assoc]
    · split
      · split
        · next h0 => simp [denP, QC.den_of_num_zero h0]
        · simp [denP]
      · simp only [denP]; rw [ih, add_left_comm]

theorem denP_polyAdd (xs : List α) (p q : Poly) :
    denP xs (polyAdd p q) = denP xs p + denP xs q := by
  induction p with
  | nil => simp [polyAdd, denP]
  | cons t p ih =>
    simp only [polyAdd, List.foldr] at *
    rw [denP_insertTerm, ih, denP, add_assoc]

theorem denP_mulTerm (xs : List α) (c : QC) (m : Mono) (q acc : Poly) :
    denP xs (mulTerm c m q acc) = QC.den' c * denM xs m * denP xs q + denP xs acc := by
  induction q with
  | nil => simp [mulTerm, denP]
  | cons t q ih =>
    simp only [mulTerm, List.foldr] at *
    rw [denP_insertTerm, ih, denP, QC.den_mul, denM_mul, mul_add, add_assoc]
    congr 1
    simp only [mul_assoc, mul_left_comm (denM xs m)]

theorem denP_polyMul (xs : List α) (p q : Poly) :
    denP xs (polyMul p q) = denP xs p * denP xs q := by
  induction p with
  | nil => simp [polyMul, denP]
  | cons t p ih =>
    simp only [polyMul, List.foldr] at *
    rw [denP_mulTerm, ih, denP, add_mul]

theorem denP_polyNeg (xs : List α) (p : Poly) : denP xs (polyNeg p) = -denP xs p := by
  induction p with
  | nil => simp [polyNeg, denP]
  | cons t p ih =>
    simp only [polyNeg, List.map] at *
    rw [denP, denP, ih, QC.den_neg, neg_mul, neg_add]

theorem denP_polyConst (xs : List α) (q : QC) : denP xs (polyConst q) = QC.den' q := by
  unfold polyConst
  split
  · next h => simp [denP, QC.den_of_num_zero h]
  · simp [denP, denM]

theorem denP_polyPow (xs : List α) (p : Poly) (n : Nat) :
    denP xs (polyPow p n) = denP xs p ^ n := by
  induction n with
  | zero => rw [polyPow, denP_polyConst, QC.den_one, pow_zero]
  | succ n ih => rw [polyPow, denP_polyMul, ih, pow_succ]

theorem norm_sound (xs : List α) (e : RExpr) : e.denote xs = denP xs e.norm := by
  induction e with
  | atom i => simp [RExpr.denote, RExpr.norm, denP, QC.den_one, denM_unit]
  | num n => rw [RExpr.denote, RExpr.norm, denP_polyConst, QC.den_ofNat]
  | add a b iha ihb => rw [RExpr.denote, RExpr.norm, denP_polyAdd, iha, ihb]
  | mul a b iha ihb => rw [RExpr.denote, RExpr.norm, denP_polyMul, iha, ihb]
  | sub a b iha ihb =>
    rw [RExpr.denote, RExpr.norm, denP_polyAdd, denP_polyNeg, iha, ihb]; rfl
  | neg a iha => rw [RExpr.denote, RExpr.norm, denP_polyNeg, iha]
  | pow a n iha => rw [RExpr.denote, RExpr.norm, denP_polyPow, iha]
  | inv n => rw [RExpr.denote, RExpr.norm, denP_polyConst, QC.den_invNat]
  | divNum a n iha =>
    rw [RExpr.denote, RExpr.norm, denP_polyMul, denP_polyConst, QC.den_invNat, iha]; rfl

/-- **Soundness of `oring`.** -/
theorem RExpr.eq_of_norm_eq (xs : List α) (e₁ e₂ : RExpr) (h : e₁.norm = e₂.norm) :
    e₁.denote xs = e₂.denote xs := by
  rw [norm_sound, norm_sound, h]

/-! ### Lemmas used by `olinarith` -/

theorem lin_le {a b : α} (h : a ≤ b) : 0 ≤ b - a := sub_nonneg.mpr h
theorem lin_lt {a b : α} (h : a < b) : 0 < b - a := sub_pos.mpr h
theorem lin_eq₁ {a b : α} (h : a = b) : 0 ≤ b - a := sub_nonneg.mpr (le_of_eq h)
theorem lin_eq₂ {a b : α} (h : a = b) : 0 ≤ a - b := sub_nonneg.mpr (ge_of_eq h)
theorem lin_nlt {a b : α} (h : ¬ a < b) : 0 ≤ a - b := sub_nonneg.mpr (not_lt.mp h)
theorem lin_nle {a b : α} (h : ¬ a ≤ b) : 0 < a - b := sub_pos.mpr (not_le.mp h)

theorem lin_mul_nonneg (k : Nat) {p : α} (h : 0 ≤ p) : 0 ≤ (k : α) * p :=
  mul_nonneg (natCast_nonneg k) h
theorem lin_mul_pos (k : Nat) (hk : 0 < k) {p : α} (h : 0 < p) : 0 < (k : α) * p :=
  mul_pos (natCast_pos hk) h

theorem lin_add_nn {a b : α} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := add_nonneg ha hb
theorem lin_add_pn {a b : α} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := add_pos_of_pos_of_nonneg ha hb
theorem lin_add_np {a b : α} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := add_pos_of_nonneg_of_pos ha hb
theorem lin_add_pp {a b : α} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := add_pos ha hb

theorem lin_contra_le (xs : List α) (S : RExpr) (n d : Nat) (hS : 0 ≤ S.denote xs)
    (h : S.norm = (RExpr.neg (RExpr.divNum (RExpr.num n) d)).norm) (hn : 0 < n) (hd : 0 < d) :
    False := by
  have e := RExpr.eq_of_norm_eq xs _ _ h
  rw [e] at hS
  simp only [RExpr.denote] at hS
  have : (0 : α) < (n : α) / (d : α) := div_pos (natCast_pos hn) (natCast_pos hd)
  exact (lt_iff_le_not_le.mp (neg_neg_iff.mpr this)).2 hS

theorem lin_contra_lt (xs : List α) (S : RExpr) (n d : Nat) (hS : 0 < S.denote xs)
    (h : S.norm = (RExpr.neg (RExpr.divNum (RExpr.num n) d)).norm) :
    False := by
  have e := RExpr.eq_of_norm_eq xs _ _ h
  rw [e] at hS
  simp only [RExpr.denote] at hS
  have : (0 : α) ≤ (n : α) / (d : α) := div_nonneg (natCast_nonneg n) (natCast_nonneg d)
  exact (lt_iff_le_not_le.mp hS).2 (neg_nonpos.mpr this)

end Denote
end Tac
end RealAnalysis
