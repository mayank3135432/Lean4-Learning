-- === Mapcode library (given) ===
universe u v w

structure MapCodeUnverified where
  {I : Type u}
  {A : Type v}
  {X : Type w}
  ρ : I → X
  F : X → X
  π : X → A
  EQX : X → X → Prop := (· = ·)
  EQX_equiv : Equivalence EQX := by exact ⟨Eq.refl, Eq.symm, Eq.trans⟩
namespace MapCodeUnverified

variable (m : MapCodeUnverified) [DecidableRel m.EQX]

partial def runTillFix (x : m.X) : m.X :=
  let x' := m.F x
  if m.EQX x' x then x else runTillFix x'

def run : m.I → m.A :=
  m.π ∘ m.runTillFix ∘ m.ρ

end MapCodeUnverified

structure Mapcode extends MapCodeUnverified where
  f : I → A
  σ : X → Nat
  θ : X → A
  EQA : A → A → Prop := (· = ·)
  EQA_equiv : Equivalence EQA := by exact ⟨Eq.refl, Eq.symm, Eq.trans⟩
  σ_decreases : ∀ x, ¬ EQX (F x) x → σ (F x) < σ x  -- variant: strictly decreases
  θ_init : ∀ i, EQA (θ (ρ i)) (f i)                 -- initialization: `θ` starts at the spec
  θ_preserved : ∀ x, EQA (θ (F x)) (θ x)            -- preservation: every step keeps `θ`
  θ_final : ∀ x, EQX (F x) x → EQA (θ x) (π x)      -- at exit `θ` is the output

namespace Mapcode
variable (m : Mapcode) [DecidableRel m.EQX]

instance : Trans m.EQA m.EQA m.EQA := ⟨m.EQA_equiv.trans⟩

def runTillFix (x : m.X) : {xf : m.X // m.EQX (m.F xf) xf ∧ m.EQA (m.θ xf) (m.θ x)} :=
  if hx : m.EQX (m.F x) x then
    ⟨x, hx, m.EQA_equiv.refl _⟩
  else
    let ⟨xf, hfix, hθ⟩ := runTillFix (m.F x)
    ⟨xf, hfix, calc
      m.EQA (m.θ xf) (m.θ (m.F x)) := hθ
      m.EQA _        (m.θ x)       := m.θ_preserved x⟩
  termination_by m.σ x
  decreasing_by exact m.σ_decreases x hx

def runWithProof (i : m.I) : {a : m.A // m.EQA a (m.f i)} :=
  let ⟨xf, hfix, hθ⟩ := m.runTillFix (m.ρ i)
  ⟨m.π xf, calc
    m.EQA (m.π xf) (m.θ xf)      := m.EQA_equiv.symm (m.θ_final xf hfix)
    m.EQA _        (m.θ (m.ρ i)) := hθ
    m.EQA _        (m.f i)       := m.θ_init i⟩

end Mapcode
-- === End of Mapcode library (given) ===


/-!
# Q1 (Set 1): Safe Charging-Window Scheduler via `Mapcode` - SOLUTION

See `Q1_Set1.lean` for the full problem statement (EV fast-charging BMS:
insert and merge a new high-current charging window into an existing
sorted, strictly-gapped schedule, preserving the "no simultaneous
peak-current draw on adjacent windows" safety property).

**Students** may use any tactic (only `sorry`/`admit`/`native_decide` and
leftover search tactics are banned). **This model solution**, as a rubric
reference, sticks to a smaller illustrative set: `intro, let, have, calc,
exact, absurd, rcases, induction, simp, omega`.

SOLUTION FILE: every `sorry` from `Q1_Set1.lean` is filled in below.
-/

namespace Mapcode.Example.ChargeScheduler

/-- A charging window is a pair `(lo, hi)`: start and end time of a
high-current charging interval. -/
abbrev ChargeWindow := Nat × Nat

/-- Sorted by start time, with a strict gap between consecutive windows
(`hi < lo'` - so no two windows share even one instant, not even an
endpoint), and every window valid (`lo ≤ hi`). This is the BMS's "no
simultaneous peak-current draw on adjacent windows" safety property. -/
@[reducible]
def SafeSchedule : List ChargeWindow → Prop
  | [] => True
  | [x] => x.1 ≤ x.2
  | (a, b) :: (c, d) :: t => a ≤ b ∧ b < c ∧ SafeSchedule ((c, d) :: t)

/-- Merge two overlapping charging windows into their time-hull. -/
def mergeWindows (x y : ChargeWindow) : ChargeWindow := (min x.1 y.1, max x.2 y.2)

/-- **Independent reference spec**: insert `nw` into `l` and merge
overlaps, by direct recursion on the raw schedule. Does not share any
code with `F` below. -/
def insertChargeWindow (nw : ChargeWindow) : List ChargeWindow → List ChargeWindow
  | [] => [nw]
  | (a, b) :: t =>
      if b < nw.1 then (a, b) :: insertChargeWindow nw t
      else if nw.2 < a then nw :: (a, b) :: t
      else insertChargeWindow (mergeWindows nw (a, b)) t

/-- One-pass accumulator version, structured exactly like the Mapcode step
`F` below (`before`/`cur`/`after`); used only to state `θ`. -/
def scheduleAux (bef : List ChargeWindow) (cur : ChargeWindow) : List ChargeWindow → List ChargeWindow
  | [] => bef ++ [cur]
  | (a, b) :: t =>
      if b < cur.1 then scheduleAux (bef ++ [(a, b)]) cur t
      else if cur.2 < a then scheduleAux (bef ++ [cur]) (a, b) t
      else scheduleAux bef (mergeWindows cur (a, b)) t

/-! ### Instructor-grade infrastructure (given; not a student obligation) -/

theorem safeSchedule_tail (a b : Nat) (t : List ChargeWindow) (h : SafeSchedule ((a, b) :: t)) :
    SafeSchedule t :=
  match t with
  | [] => True.intro
  | (c, d) :: rest => h.2.2

theorem safeSchedule_valid_head (x : ChargeWindow) (t : List ChargeWindow) (h : SafeSchedule (x :: t)) :
    x.1 ≤ x.2 := by
  match t with
  | [] => exact h
  | (c, d) :: rest => exact h.1

theorem insertChargeWindow_noop (nw : ChargeWindow) (t : List ChargeWindow) (hv : nw.1 ≤ nw.2)
    (hbefore : ∀ p ∈ t, nw.2 < p.1) (ht : SafeSchedule t) :
    insertChargeWindow nw t = nw :: t := by
  match t, hbefore, ht with
  | [], _, _ => rfl
  | (c, d) :: tl, hbefore, ht =>
    have hlt : nw.2 < c := hbefore (c, d) (by simp)
    have hcd : c ≤ d := safeSchedule_valid_head (c, d) tl ht
    have hnotfirst : ¬ d < nw.1 := by omega
    show (if d < nw.1 then (c, d) :: insertChargeWindow nw tl
          else if nw.2 < c then nw :: (c, d) :: tl
          else insertChargeWindow (mergeWindows nw (c, d)) tl) = nw :: (c, d) :: tl
    rw [if_neg hnotfirst, if_pos hlt]

theorem safeSchedule_lt_all : ∀ (t : List ChargeWindow) (a b : Nat), SafeSchedule ((a, b) :: t) →
    ∀ p ∈ t, b < p.1 := by
  intro t
  induction t with
  | nil => intro a b _ p hp; exact absurd hp (by simp)
  | cons hd tl ih =>
    obtain ⟨c, d⟩ := hd
    intro a b h p hp
    rcases List.mem_cons.mp hp with hp | hp
    · subst hp; exact h.2.1
    · have hcd : c ≤ d := safeSchedule_valid_head (c, d) tl h.2.2
      have hbd : b < d := Nat.lt_of_lt_of_le h.2.1 hcd
      exact Nat.lt_trans hbd (ih c d h.2.2 p hp)

/-- Correctness bridge: the one-pass accumulator `scheduleAux` agrees with
the independent spec `insertChargeWindow`, given that the remaining
schedule is `SafeSchedule`. -/
theorem scheduleAux_eq_spec (bef : List ChargeWindow) (cur : ChargeWindow) (l : List ChargeWindow)
    (ht : SafeSchedule l) :
    scheduleAux bef cur l = bef ++ insertChargeWindow cur l := by
  induction l generalizing bef cur with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨a, b⟩ := hd
    have hcd : a ≤ b := safeSchedule_valid_head (a, b) tl ht
    have htl : SafeSchedule tl := safeSchedule_tail a b tl ht
    show (if b < cur.1 then scheduleAux (bef ++ [(a, b)]) cur tl
          else if cur.2 < a then scheduleAux (bef ++ [cur]) (a, b) tl
          else scheduleAux bef (mergeWindows cur (a, b)) tl)
        = bef ++ (if b < cur.1 then (a, b) :: insertChargeWindow cur tl
                   else if cur.2 < a then cur :: (a, b) :: tl
                   else insertChargeWindow (mergeWindows cur (a, b)) tl)
    rcases Nat.lt_or_ge b cur.1 with hb | hb
    · rw [if_pos hb, if_pos hb, ih (bef ++ [(a, b)]) cur htl]
      exact List.append_assoc bef [(a, b)] (insertChargeWindow cur tl)
    · have hb' : ¬ b < cur.1 := Nat.not_lt.mpr hb
      rw [if_neg hb', if_neg hb']
      rcases Nat.lt_or_ge cur.2 a with ha | ha
      · rw [if_pos ha, if_pos ha, ih (bef ++ [cur]) (a, b) htl,
          insertChargeWindow_noop (a, b) tl hcd (safeSchedule_lt_all tl a b ht) htl]
        exact List.append_assoc bef [cur] ((a, b) :: tl)
      · have ha' : ¬ cur.2 < a := Nat.not_lt.mpr ha
        rw [if_neg ha', if_neg ha', ih bef (mergeWindows cur (a, b)) htl]

/-- `SafeSchedule` as "every window valid, and every earlier window ends
strictly before every later one starts". The pairwise form composes with
`++`, which the state invariant below needs. -/
theorem safeSchedule_iff : ∀ (l : List ChargeWindow),
    SafeSchedule l ↔ (∀ p ∈ l, p.1 ≤ p.2) ∧ l.Pairwise (fun p q => p.2 < q.1)
  | [] => by simp
  | [x] => by simp
  | (a, b) :: (c, d) :: t => by
    have ih := safeSchedule_iff ((c, d) :: t)
    constructor
    · intro h
      have hall := safeSchedule_lt_all ((c, d) :: t) a b h
      have ht := ih.mp h.2.2
      exact ⟨fun p hp => by
          rcases List.mem_cons.mp hp with hp | hp
          · subst hp; exact h.1
          · exact ht.1 p hp,
        List.pairwise_cons.mpr ⟨hall, ht.2⟩⟩
    · intro ⟨hv, hp⟩
      have hp' := List.pairwise_cons.mp hp
      exact ⟨hv (a, b) (by simp), hp'.1 (c, d) (by simp),
        ih.mpr ⟨fun p hp => hv p (List.mem_cons_of_mem _ hp), hp'.2⟩⟩

/-! ### State type and step function (given) -/

abbrev XTriple := List ChargeWindow × ChargeWindow × List ChargeWindow

/-- State invariant: the unread suffix `after` is safe, the emitted prefix
`before ++ [cur]` is safe, and everything emitted ends before anything
unread starts. Strong enough that `π` (read off at any state) is a safe
schedule. -/
def XInv (s : XTriple) : Prop :=
  SafeSchedule s.2.2 ∧ SafeSchedule (s.1 ++ [s.2.1]) ∧ ∀ p ∈ s.1, ∀ q ∈ s.2.2, p.2 < q.1

abbrev X := {s : XTriple // XInv s}

theorem XInv_init (nw : ChargeWindow) (hv : nw.1 ≤ nw.2) (l : List ChargeWindow)
    (hl : SafeSchedule l) : XInv ([], nw, l) :=
  ⟨hl, hv, fun _ hp => absurd hp (by simp)⟩

theorem XInv_before {bef : List ChargeWindow} {cur : ChargeWindow} {a b : Nat}
    {t : List ChargeWindow} (h : XInv (bef, cur, (a, b) :: t)) (hb : b < cur.1) :
    XInv (bef ++ [(a, b)], cur, t) := by
  rcases h with ⟨hl, hbc, hsep⟩
  have hab := safeSchedule_valid_head (a, b) t hl
  have hlt := safeSchedule_lt_all t a b hl
  refine ⟨safeSchedule_tail a b t hl, ?_, ?_⟩
  · rw [safeSchedule_iff] at hbc ⊢
    have hcur := hbc.1 cur (by simp)
    have hbc2 := List.pairwise_append.mp hbc.2
    refine ⟨?_, List.pairwise_append.mpr
      ⟨List.pairwise_append.mpr ⟨hbc2.1, List.pairwise_singleton _ _, ?_⟩,
       List.pairwise_singleton _ _, ?_⟩⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · rcases List.mem_append.mp hp with hp | hp
        · exact hbc.1 p (List.mem_append_left _ hp)
        · rw [List.mem_singleton.mp hp]; exact hab
      · rw [List.mem_singleton.mp hp]; exact hcur
    · intro p hp q hq
      rw [List.mem_singleton.mp hq]
      exact hsep p hp _ (by simp)
    · intro p hp q hq
      rw [List.mem_singleton.mp hq]
      rcases List.mem_append.mp hp with hp | hp
      · exact hbc2.2.2 p hp cur (by simp)
      · rw [List.mem_singleton.mp hp]; exact hb
  · intro p hp q hq
    rcases List.mem_append.mp hp with hp | hp
    · exact hsep p hp q (List.mem_cons_of_mem _ hq)
    · rw [List.mem_singleton.mp hp]; exact hlt q hq

theorem XInv_after {bef : List ChargeWindow} {cur : ChargeWindow} {a b : Nat}
    {t : List ChargeWindow} (h : XInv (bef, cur, (a, b) :: t)) (ha : cur.2 < a) :
    XInv (bef ++ [cur], (a, b), t) := by
  rcases h with ⟨hl, hbc, hsep⟩
  have hab := safeSchedule_valid_head (a, b) t hl
  have hlt := safeSchedule_lt_all t a b hl
  refine ⟨safeSchedule_tail a b t hl, ?_, ?_⟩
  · rw [safeSchedule_iff] at hbc ⊢
    refine ⟨?_, List.pairwise_append.mpr ⟨hbc.2, List.pairwise_singleton _ _, ?_⟩⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hbc.1 p hp
      · rw [List.mem_singleton.mp hp]; exact hab
    · intro p hp q hq
      rw [List.mem_singleton.mp hq]
      rcases List.mem_append.mp hp with hp | hp
      · exact hsep p hp _ (by simp)
      · rw [List.mem_singleton.mp hp]; exact ha
  · intro p hp q hq
    have hq1 := hlt q hq
    rcases List.mem_append.mp hp with hp | hp
    · exact hsep p hp q (List.mem_cons_of_mem _ hq)
    · rw [List.mem_singleton.mp hp]; omega

theorem XInv_overlap {bef : List ChargeWindow} {cur : ChargeWindow} {a b : Nat}
    {t : List ChargeWindow} (h : XInv (bef, cur, (a, b) :: t)) :
    XInv (bef, mergeWindows cur (a, b), t) := by
  rcases h with ⟨hl, hbc, hsep⟩
  have hab := safeSchedule_valid_head (a, b) t hl
  refine ⟨safeSchedule_tail a b t hl, ?_, ?_⟩
  · rw [safeSchedule_iff] at hbc ⊢
    have hcur := hbc.1 cur (by simp)
    have hbc2 := List.pairwise_append.mp hbc.2
    refine ⟨?_, List.pairwise_append.mpr ⟨hbc2.1, List.pairwise_singleton _ _, ?_⟩⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hbc.1 p (List.mem_append_left _ hp)
      · rw [List.mem_singleton.mp hp]
        simp only [mergeWindows]; omega
    · intro p hp q hq
      rw [List.mem_singleton.mp hq]
      have h1 := hbc2.2.2 p hp cur (by simp)
      have h2 := hsep p hp (a, b) (by simp)
      simp only [mergeWindows]; omega
  · intro p hp q hq
    exact hsep p hp q (List.mem_cons_of_mem _ hq)

def F (x : X) : X :=
  match x with
  | ⟨(bef, cur, []), h⟩ => ⟨(bef, cur, []), h⟩
  | ⟨(bef, cur, (a, b) :: t), h⟩ =>
      if hb : b < cur.1 then
        ⟨(bef ++ [(a, b)], cur, t), XInv_before h hb⟩
      else if ha : cur.2 < a then
        ⟨(bef ++ [cur], (a, b), t), XInv_after h ha⟩
      else
        ⟨(bef, mergeWindows cur (a, b), t), XInv_overlap h⟩

theorem F_nil (bef : List ChargeWindow) (cur : ChargeWindow) (h : XInv (bef, cur, [])) :
    F ⟨(bef, cur, []), h⟩ = ⟨(bef, cur, []), h⟩ := rfl

theorem F_before (bef : List ChargeWindow) (cur : ChargeWindow) (a b : Nat) (t : List ChargeWindow)
    (h : XInv (bef, cur, (a, b) :: t)) (hb : b < cur.1) :
    F ⟨(bef, cur, (a, b) :: t), h⟩ = ⟨(bef ++ [(a, b)], cur, t), XInv_before h hb⟩ :=
  dif_pos hb

theorem F_after (bef : List ChargeWindow) (cur : ChargeWindow) (a b : Nat) (t : List ChargeWindow)
    (h : XInv (bef, cur, (a, b) :: t)) (hb : ¬ b < cur.1) (ha : cur.2 < a) :
    F ⟨(bef, cur, (a, b) :: t), h⟩ = ⟨(bef ++ [cur], (a, b), t), XInv_after h ha⟩ := by
  show (if hb : b < cur.1 then (⟨(bef ++ [(a, b)], cur, t), XInv_before h hb⟩ : X)
        else if ha : cur.2 < a then ⟨(bef ++ [cur], (a, b), t), XInv_after h ha⟩
        else ⟨(bef, mergeWindows cur (a, b), t), XInv_overlap h⟩)
      = ⟨(bef ++ [cur], (a, b), t), XInv_after h ha⟩
  rw [dif_neg hb, dif_pos ha]

theorem F_overlap (bef : List ChargeWindow) (cur : ChargeWindow) (a b : Nat) (t : List ChargeWindow)
    (h : XInv (bef, cur, (a, b) :: t)) (hb : ¬ b < cur.1) (ha : ¬ cur.2 < a) :
    F ⟨(bef, cur, (a, b) :: t), h⟩ = ⟨(bef, mergeWindows cur (a, b), t), XInv_overlap h⟩ := by
  show (if hb : b < cur.1 then (⟨(bef ++ [(a, b)], cur, t), XInv_before h hb⟩ : X)
        else if ha : cur.2 < a then ⟨(bef ++ [cur], (a, b), t), XInv_after h ha⟩
        else ⟨(bef, mergeWindows cur (a, b), t), XInv_overlap h⟩)
      = ⟨(bef, mergeWindows cur (a, b), t), XInv_overlap h⟩
  rw [dif_neg hb, dif_neg ha]

/-- Running the accumulator from any invariant-respecting state yields a
safe schedule; this is what lets `θ` and `f` land in `A`. -/
theorem scheduleAux_safe (bef : List ChargeWindow) (cur : ChargeWindow) (l : List ChargeWindow)
    (h : XInv (bef, cur, l)) : SafeSchedule (scheduleAux bef cur l) := by
  induction l generalizing bef cur with
  | nil => exact h.2.1
  | cons hd tl ih =>
    obtain ⟨a, b⟩ := hd
    show SafeSchedule (if b < cur.1 then scheduleAux (bef ++ [(a, b)]) cur tl
          else if cur.2 < a then scheduleAux (bef ++ [cur]) (a, b) tl
          else scheduleAux bef (mergeWindows cur (a, b)) tl)
    rcases Nat.lt_or_ge b cur.1 with hb | hb
    · rw [if_pos hb]; exact ih _ _ (XInv_before h hb)
    · rw [if_neg (Nat.not_lt.mpr hb)]
      rcases Nat.lt_or_ge cur.2 a with ha | ha
      · rw [if_pos ha]; exact ih _ _ (XInv_after h ha)
      · rw [if_neg (Nat.not_lt.mpr ha)]; exact ih _ _ (XInv_overlap h)

/-- The spec output is safe whenever the new window is valid and the old
schedule is safe. -/
theorem insertChargeWindow_safe (nw : ChargeWindow) (hv : nw.1 ≤ nw.2) (l : List ChargeWindow)
    (hl : SafeSchedule l) : SafeSchedule (insertChargeWindow nw l) := by
  have h := scheduleAux_safe [] nw l (XInv_init nw hv l hl)
  rw [scheduleAux_eq_spec [] nw l hl] at h
  simpa using h

/-- A charging window with `lo ≤ hi`. -/
abbrev ValidWindow := {p : ChargeWindow // p.1 ≤ p.2}

/-- A schedule satisfying the BMS safety property. -/
abbrev SafeSched := {l : List ChargeWindow // SafeSchedule l}

abbrev ScheduleInput := ValidWindow × SafeSched

@[reducible]
def safeScheduleMC : MapCodeUnverified where
  I := ScheduleInput
  A := SafeSched
  X := X
  ρ p := ⟨([], p.1.1, p.2.1), XInv_init p.1.1 p.1.2 p.2.1 p.2.2⟩
  F := F
  π x := ⟨x.val.1 ++ [x.val.2.1], x.property.2.1⟩

/-- `safeScheduleMCV`, verified against the independent spec
`insertChargeWindow`.

* `σ x = x.val.2.2.length` (`after`'s length) strictly decreases every step.
* `θ x = scheduleAux x.val.1 x.val.2.1 x.val.2.2` is the loop invariant,
  proved equal to the spec at the start (`θ_init`, via
  `scheduleAux_eq_spec`), by every step (`θ_preserved`), and at the
  fixpoint (`θ_final`). It is safe by `scheduleAux_safe`. -/
@[reducible]
def safeScheduleMCV : Mapcode where
  toMapCodeUnverified := safeScheduleMC
  f p := ⟨insertChargeWindow p.1.1 p.2.1, insertChargeWindow_safe p.1.1 p.1.2 p.2.1 p.2.2⟩
  σ x := x.val.2.2.length
  θ x := ⟨scheduleAux x.val.1 x.val.2.1 x.val.2.2,
    scheduleAux_safe x.val.1 x.val.2.1 x.val.2.2 x.property⟩
  θ_init i := by
    have h := scheduleAux_eq_spec [] i.1.1 i.2.1 i.2.2
    simp at h
    exact Subtype.ext h
  σ_decreases := by
    intro x hne
    rcases x with ⟨⟨bef, cur, l⟩, h⟩
    rcases l with _ | ⟨⟨a, b⟩, t⟩
    · exact absurd (F_nil bef cur h) hne
    · rcases Nat.lt_or_ge b cur.1 with hb | hb
      · have heq := F_before bef cur a b t h hb
        simp [heq]
      · have hb' : ¬ b < cur.1 := Nat.not_lt.mpr hb
        rcases Nat.lt_or_ge cur.2 a with ha | ha
        · have heq := F_after bef cur a b t h hb' ha
          simp [heq]
        · have ha' : ¬ cur.2 < a := Nat.not_lt.mpr ha
          have heq := F_overlap bef cur a b t h hb' ha'
          simp [heq]
  θ_preserved := by
    intro x
    apply Subtype.ext
    rcases x with ⟨⟨bef, cur, l⟩, h⟩
    rcases l with _ | ⟨⟨a, b⟩, t⟩
    · exact congrArg (fun y => scheduleAux y.val.1 y.val.2.1 y.val.2.2) (F_nil bef cur h)
    · rcases Nat.lt_or_ge b cur.1 with hb | hb
      · have heq := F_before bef cur a b t h hb
        have h1 := congrArg (fun y => scheduleAux y.val.1 y.val.2.1 y.val.2.2) heq
        have h2 : scheduleAux bef cur ((a, b) :: t) = scheduleAux (bef ++ [(a, b)]) cur t := by
          simp [scheduleAux, hb]
        exact h1.trans h2.symm
      · have hb' : ¬ b < cur.1 := Nat.not_lt.mpr hb
        rcases Nat.lt_or_ge cur.2 a with ha | ha
        · have heq := F_after bef cur a b t h hb' ha
          have h1 := congrArg (fun y => scheduleAux y.val.1 y.val.2.1 y.val.2.2) heq
          have h2 : scheduleAux bef cur ((a, b) :: t) = scheduleAux (bef ++ [cur]) (a, b) t := by
            simp [scheduleAux, hb', ha]
          exact h1.trans h2.symm
        · have ha' : ¬ cur.2 < a := Nat.not_lt.mpr ha
          have heq := F_overlap bef cur a b t h hb' ha'
          have h1 := congrArg (fun y => scheduleAux y.val.1 y.val.2.1 y.val.2.2) heq
          have h2 : scheduleAux bef cur ((a, b) :: t) = scheduleAux bef (mergeWindows cur (a, b)) t := by
            simp [scheduleAux, hb', ha']
          exact h1.trans h2.symm
  θ_final := by
    intro x hfix
    rcases x with ⟨⟨bef, cur, l⟩, h⟩
    rcases l with _ | ⟨⟨a, b⟩, t⟩
    · rfl
    · rcases Nat.lt_or_ge b cur.1 with hb | hb
      · have heq := F_before bef cur a b t h hb
        have e := congrArg Subtype.val (heq.symm.trans hfix)
        have hlen : t.length = ((a, b) :: t).length := congrArg (fun p => p.2.2.length) e
        simp at hlen
      · have hb' : ¬ b < cur.1 := Nat.not_lt.mpr hb
        rcases Nat.lt_or_ge cur.2 a with ha | ha
        · have heq := F_after bef cur a b t h hb' ha
          have e := congrArg Subtype.val (heq.symm.trans hfix)
          have hlen : t.length = ((a, b) :: t).length := congrArg (fun p => p.2.2.length) e
          simp at hlen
        · have ha' : ¬ cur.2 < a := Nat.not_lt.mpr ha
          have heq := F_overlap bef cur a b t h hb' ha'
          have e := congrArg Subtype.val (heq.symm.trans hfix)
          have hlen : t.length = ((a, b) :: t).length := congrArg (fun p => p.2.2.length) e
          simp at hlen

/-- The verified "insert charging window and merge overlaps" computation
that the BMS calls before approving a new high-current request. -/
def scheduleCharge (nw : ValidWindow) (l : SafeSched) :
    {r : SafeSched // r = ⟨insertChargeWindow nw.1 l.1, insertChargeWindow_safe nw.1 nw.2 l.1 l.2⟩} :=
  safeScheduleMCV.runWithProof (nw, l)

-- sanity checks
example : SafeSchedule [(1, 3), (6, 9)] := ⟨by decide, by decide, by decide⟩
example : SafeSchedule ([] : List ChargeWindow) := True.intro

#eval (scheduleCharge ⟨(2, 5), by decide⟩ ⟨[(1, 3), (6, 9)], ⟨by decide, by decide, by decide⟩⟩).val.val
-- [(1, 5), (6, 9)]
#guard (scheduleCharge ⟨(2, 5), by decide⟩ ⟨[(1, 3), (6, 9)], ⟨by decide, by decide, by decide⟩⟩).val.val
  = [(1, 5), (6, 9)]

#eval (scheduleCharge ⟨(4, 8), by decide⟩
    ⟨[(1, 2), (3, 5), (9, 10)], ⟨by decide, by decide, by decide⟩⟩).val.val
-- [(1, 2), (3, 8), (9, 10)]
#guard (scheduleCharge ⟨(4, 8), by decide⟩
    ⟨[(1, 2), (3, 5), (9, 10)], ⟨by decide, by decide, by decide⟩⟩).val.val
  = [(1, 2), (3, 8), (9, 10)]

#eval (scheduleCharge ⟨(6, 8), by decide⟩ ⟨[], True.intro⟩).val.val  -- [(6, 8)]
#guard (scheduleCharge ⟨(6, 8), by decide⟩ ⟨[], True.intro⟩).val.val = [(6, 8)]

#eval (scheduleCharge ⟨(0, 0), by decide⟩
    ⟨[(3, 5), (6, 7), (8, 10)], ⟨by decide, by decide, by decide⟩⟩).val.val
-- [(0, 0), (3, 5), (6, 7), (8, 10)]
#guard (scheduleCharge ⟨(0, 0), by decide⟩
    ⟨[(3, 5), (6, 7), (8, 10)], ⟨by decide, by decide, by decide⟩⟩).val.val
  = [(0, 0), (3, 5), (6, 7), (8, 10)]

end Mapcode.Example.ChargeScheduler
