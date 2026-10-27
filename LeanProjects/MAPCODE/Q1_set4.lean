-- === Mapcode library (given) ===
universe u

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
# Q1 (Set 4): "Safe Bolus Priority Scheduling" via `Mapcode`

**Problem (infusion-pump safety, SOLUTION).** A smart infusion pump keeps a
*capacity-bounded* queue of PENDING bolus requests, sorted by urgency
(`priority`, ties broken by `id` -- the order the request was raised, so
that two equally-urgent requests are serviced oldest-first). `cap` is the
queue's fixed capacity (how many pending requests the controller can track
at once -- a hardware/firmware limit). When a new bolus request arrives it
must be inserted at its correct sorted position; **there is no
overlap/merge logic at all** here (that was Set 1's problem) -- this is a
capacity-bounded *priority queue with eviction*: if, after inserting the
new request, the queue would exceed `cap`, the single lowest-priority
entry (the tail of the sorted queue) is evicted so the queue returns to
exactly `cap` (or fewer, if it started below capacity).

**Refinement type.** `PendingSorted : List Req → Prop` is a genuinely
non-vacuous structural invariant ("sorted by `outranks`"); it is exactly
what the step function `F` below needs re-certified on every step, the
same role `SafeSchedule`/`DoseSafe` played in Set 1/the original.

**Independent spec.** `insertSpec` is a direct, from-scratch recursive
definition ("scan for the first entry that doesn't outrank `cur`, splice
`cur` there, leave everything else untouched") -- it shares no code with
`F`'s accumulator `insertAux` below. The bridging lemma
`insertAux_eq_spec` is real inductive content: it requires establishing
that `outranks` is a total, "antisymmetric for distinct elements" order
(`outranks_total`, `outranks_asymm_of_ne`), and that a sorted list's head
outranks every later element (`pendingSorted_head_outranks`, itself a
genuine induction using transitivity), before the main bridging induction
goes through.

Replace each `sorry` below. Change nothing before the `:=`.
-/

namespace Mapcode.Example.PumpQueue

/-- A pending bolus request: `(priority, id)`. Higher `priority` is more
urgent; among equal priorities, the smaller `id` (earlier-raised request)
goes first. -/
abbrev Req := Nat × Nat

/-- `outranks a b`: `a` belongs at or before `b` in the pending queue --
either `a` is strictly more urgent, or they're equally urgent and `a` was
raised first (or is the same request). -/
abbrev outranks (a b : Req) : Prop := b.1 < a.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)

/-- Sorted by `outranks`: the invariant every pending queue the controller
maintains must satisfy, so that scanning for an insertion point (`F`
below) is correct. Structurally recursive, exactly in the style of the
given library's refinement-type examples. -/
@[reducible]
def PendingSorted : List Req → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => outranks a b ∧ PendingSorted (b :: t)

/-! ### `outranks` is a total order that is antisymmetric across distinct
requests (given; ordinary `omega` plumbing on the two `Nat` components). -/

theorem outranks_total (a b : Req) : outranks a b ∨ outranks b a := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only [outranks]
  omega

theorem outranks_trans {a b c : Req} (hab : outranks a b) (hbc : outranks b c) :
    outranks a c := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨c1, c2⟩ := c
  simp only [outranks] at hab hbc ⊢
  omega

theorem outranks_asymm_of_ne {a b : Req} (hab : outranks a b) (hne : a ≠ b) :
    ¬ outranks b a := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only [outranks] at hab ⊢
  simp only [ne_eq, Prod.mk.injEq, not_and] at hne
  omega

theorem outranks_refl (a : Req) : outranks a a := Or.inr ⟨rfl, Nat.le_refl a.2⟩

/-- A `PendingSorted` list's head outranks *every* later element, not just
the next one -- this needs `outranks_trans`, chained along the list. -/
theorem pendingSorted_head_outranks : ∀ (a : Req) (l : List Req),
    PendingSorted (a :: l) → ∀ x ∈ l, outranks a x := by
  intro a l
  induction l generalizing a with
  | nil => intro _ x hx; simp at hx
  | cons b t ih =>
    intro h x hx
    have hab : outranks a b := h.1
    have hbt : PendingSorted (b :: t) := h.2
    rcases List.mem_cons.mp hx with hx | hx
    · subst hx; exact hab
    · exact outranks_trans hab (ih b hbt x hx)

/-! ### Independent reference spec (does not share any code with `F` or
its accumulator `insertAux` below): scan `l` for the first entry that does
*not* outrank `cur`, splice `cur` in right before it, and leave the rest
of `l` untouched. -/
def insertSpec (cur : Req) : List Req → List Req
  | [] => [cur]
  | a :: t => if outranks a cur then a :: insertSpec cur t else cur :: a :: t

/-- If `a` outranks every element of `t`, scanning for `a`'s insertion
point in `t` is a no-op (everything in `t` keeps its place after `a`).
Genuine induction: the recursive case must further distinguish whether
the head of `t` literally equals `a` (then we must recurse again) or not
(then `outranks_asymm_of_ne` finishes it in one step). -/
theorem insertSpec_eq_cons (a : Req) (t : List Req) (hall : ∀ x ∈ t, outranks a x) :
    insertSpec a t = a :: t := by
  induction t with
  | nil => rfl
  | cons x t' ih =>
    have hax : outranks a x := hall x (by simp)
    by_cases hxa : x = a
    · subst hxa
      have hrec : insertSpec x t' = x :: t' := ih (fun y hy => hall y (by simp [hy]))
      show (if outranks x x then x :: insertSpec x t' else x :: x :: t') = x :: x :: t'
      rw [if_pos (outranks_refl x), hrec]
    · have hne : a ≠ x := fun h => hxa h.symm
      have hnot : ¬ outranks x a := outranks_asymm_of_ne hax hne
      show (if outranks x a then x :: insertSpec a t' else a :: x :: t') = a :: x :: t'
      rw [if_neg hnot]

/-- Accumulator version, structured exactly like the Mapcode step `F`
below (a `before`/`current`/`after` scan, `before` threaded as `bef`);
used only to state `θ`. -/
def insertAux (bef : List Req) (cur : Req) : List Req → List Req
  | [] => bef ++ [cur]
  | a :: t => if outranks a cur then insertAux (bef ++ [a]) cur t else insertAux (bef ++ [cur]) a t

/-! ### Instructor-grade infrastructure (given; not a student obligation) -/

/-- The STUDENT fills this in (the refinement-type "invariant-preservation
side-condition"): the tail of a `PendingSorted` list is `PendingSorted`.
Used inline by `F` below to re-certify the invariant on every step. -/
theorem pendingSorted_tail (a : Req) (t : List Req) (h : PendingSorted (a :: t)) :
    PendingSorted t := by
  match t, h with
  | [], _ => trivial
  | _ :: _, h => exact h.2

/-- Correctness bridge: the accumulator `insertAux` agrees with the
independent spec `insertSpec`, given that the remaining queue is
`PendingSorted`. Real inductive content: the "flush `cur`, promote `a`"
branch needs `pendingSorted_head_outranks` + `insertSpec_eq_cons` to show
the cascade that follows matches a one-shot splice. Instructor
infrastructure, not one of the four student obligations. -/
theorem insertAux_eq_spec (bef : List Req) (cur : Req) (l : List Req) (hl : PendingSorted l) :
    insertAux bef cur l = bef ++ insertSpec cur l := by
  induction l generalizing bef cur with
  | nil => rfl
  | cons a t ih =>
    have htl : PendingSorted t := pendingSorted_tail a t hl
    show (if outranks a cur then insertAux (bef ++ [a]) cur t else insertAux (bef ++ [cur]) a t)
        = bef ++ (if outranks a cur then a :: insertSpec cur t else cur :: a :: t)
    by_cases hac : outranks a cur
    · rw [if_pos hac, if_pos hac, ih (bef ++ [a]) cur htl]
      exact (List.append_assoc bef [a] (insertSpec cur t))
    · rw [if_neg hac, if_neg hac]
      have hall : ∀ x ∈ t, outranks a x := pendingSorted_head_outranks a t hl
      have hspec_t : insertSpec a t = a :: t := insertSpec_eq_cons a t hall
      rw [ih (bef ++ [cur]) a htl, hspec_t]
      exact (List.append_assoc bef [cur] (a :: t))

/-- `PendingSorted` as `List.Pairwise outranks`. The pairwise form composes
with `++`, which the state invariant below needs. -/
theorem pendingSorted_iff : ∀ (l : List Req), PendingSorted l ↔ l.Pairwise outranks
  | [] => by simp
  | [_] => by simp
  | a :: b :: t => by
    have ih := pendingSorted_iff (b :: t)
    constructor
    · intro h
      exact List.pairwise_cons.mpr ⟨pendingSorted_head_outranks a (b :: t) h, ih.mp h.2⟩
    · intro h
      have h' := List.pairwise_cons.mp h
      exact ⟨h'.1 b (by simp), ih.mpr h'.2⟩

/-! ### State type and step function (given) -/

/-- State: `before` (output already finalized, in sorted order), `cur`
(the request currently being scanned into position), `after` (remaining
un-scanned part of the existing queue). -/
abbrev XTriple := List Req × Req × List Req

/-- The refinement-type invariant carried by every value of `X`: the
remaining queue `after` is `PendingSorted`, the finalized output
`before ++ [cur]` is `PendingSorted`, and everything in `before` outranks
everything still in `after`. Strong enough that `π` (read off at any
state) is a sorted queue. -/
def XInv (s : XTriple) : Prop :=
  PendingSorted s.2.2 ∧ PendingSorted (s.1 ++ [s.2.1]) ∧ ∀ p ∈ s.1, ∀ q ∈ s.2.2, outranks p q

abbrev X := {s : XTriple // XInv s}

theorem XInv_init (cur : Req) (l : List Req) (hl : PendingSorted l) : XInv ([], cur, l) :=
  ⟨hl, trivial, fun _ hp => absurd hp (by simp)⟩

theorem XInv_move {bef : List Req} {cur a : Req} {t : List Req}
    (h : XInv (bef, cur, a :: t)) (hac : outranks a cur) : XInv (bef ++ [a], cur, t) := by
  rcases h with ⟨hl, hbc, hsep⟩
  have hall := pendingSorted_head_outranks a t hl
  refine ⟨pendingSorted_tail a t hl, ?_, ?_⟩
  · rw [pendingSorted_iff] at hbc ⊢
    have hbc2 := List.pairwise_append.mp hbc
    refine List.pairwise_append.mpr
      ⟨List.pairwise_append.mpr ⟨hbc2.1, List.pairwise_singleton _ _, ?_⟩,
       List.pairwise_singleton _ _, ?_⟩
    · intro p hp q hq
      rw [List.mem_singleton.mp hq]
      exact hsep p hp a (by simp)
    · intro p hp q hq
      rw [List.mem_singleton.mp hq]
      rcases List.mem_append.mp hp with hp | hp
      · exact hbc2.2.2 p hp cur (by simp)
      · rw [List.mem_singleton.mp hp]; exact hac
  · intro p hp q hq
    rcases List.mem_append.mp hp with hp | hp
    · exact hsep p hp q (List.mem_cons_of_mem _ hq)
    · rw [List.mem_singleton.mp hp]; exact hall q hq

theorem XInv_flush {bef : List Req} {cur a : Req} {t : List Req}
    (h : XInv (bef, cur, a :: t)) (hac : ¬ outranks a cur) : XInv (bef ++ [cur], a, t) := by
  rcases h with ⟨hl, hbc, hsep⟩
  have hall := pendingSorted_head_outranks a t hl
  have hca : outranks cur a := (outranks_total a cur).resolve_left hac
  refine ⟨pendingSorted_tail a t hl, ?_, ?_⟩
  · rw [pendingSorted_iff] at hbc ⊢
    refine List.pairwise_append.mpr ⟨hbc, List.pairwise_singleton _ _, ?_⟩
    intro p hp q hq
    rw [List.mem_singleton.mp hq]
    rcases List.mem_append.mp hp with hp | hp
    · exact hsep p hp a (by simp)
    · rw [List.mem_singleton.mp hp]; exact hca
  · intro p hp q hq
    rcases List.mem_append.mp hp with hp | hp
    · exact hsep p hp q (List.mem_cons_of_mem _ hq)
    · rw [List.mem_singleton.mp hp]; exact outranks_trans hca (hall q hq)

/-- One step: look at the head `a` of `after`.
* If `a` still outranks `cur` (it belongs ahead of `cur`), move it to
  `before` and keep scanning with the same `cur`.
* Otherwise `cur` belongs right here: flush `cur` into `before` and
  promote `a` to be the new `cur` -- by `pendingSorted_head_outranks`,
  `a` already outranks everything still in `after`, so this cascades
  (correctly) through to the end without ever re-ordering anything.
In every branch `after` shrinks by exactly one element, and
`XInv_move`/`XInv_flush` re-certify the invariant. -/
def F (x : X) : X :=
  match x with
  | ⟨(bef, cur, []), h⟩ => ⟨(bef, cur, []), h⟩
  | ⟨(bef, cur, a :: t), h⟩ =>
      if hac : outranks a cur then
        ⟨(bef ++ [a], cur, t), XInv_move h hac⟩
      else
        ⟨(bef ++ [cur], a, t), XInv_flush h hac⟩

/-- Unfolding equations for `F`, one per branch (given, direct
consequences of `dif_pos`/`dif_neg` -- the student uses these, not the raw
`if`s). -/
theorem F_nil (bef : List Req) (cur : Req) (h : XInv (bef, cur, [])) :
    F ⟨(bef, cur, []), h⟩ = ⟨(bef, cur, []), h⟩ := rfl

theorem F_move (bef : List Req) (cur : Req) (a : Req) (t : List Req)
    (h : XInv (bef, cur, a :: t)) (ha : outranks a cur) :
    F ⟨(bef, cur, a :: t), h⟩ = ⟨(bef ++ [a], cur, t), XInv_move h ha⟩ :=
  dif_pos ha

theorem F_flush (bef : List Req) (cur : Req) (a : Req) (t : List Req)
    (h : XInv (bef, cur, a :: t)) (ha : ¬ outranks a cur) :
    F ⟨(bef, cur, a :: t), h⟩ = ⟨(bef ++ [cur], a, t), XInv_flush h ha⟩ :=
  dif_neg ha

/-- Drop the single lowest-priority (last) entry if the list is over
capacity. Since every value we ever call this on comes from inserting
exactly one extra request into a list that was already at most `cap`
long, one `dropLast` always suffices. -/
def trimToCap (cap : Nat) (l : List Req) : List Req :=
  if l.length ≤ cap then l else l.dropLast

/-- Evicting the tail keeps a queue sorted. -/
theorem trimToCap_sorted (cap : Nat) (l : List Req) (hl : PendingSorted l) :
    PendingSorted (trimToCap cap l) := by
  unfold trimToCap
  split
  · exact hl
  · rw [pendingSorted_iff] at hl ⊢
    exact hl.sublist (List.dropLast_sublist l)

/-- Running the accumulator from any invariant-respecting state yields a
sorted queue; this is what lets `θ` and `f` land in `A`. -/
theorem insertAux_sorted (bef : List Req) (cur : Req) (l : List Req)
    (h : XInv (bef, cur, l)) : PendingSorted (insertAux bef cur l) := by
  induction l generalizing bef cur with
  | nil => exact h.2.1
  | cons a t ih =>
    show PendingSorted (if outranks a cur then insertAux (bef ++ [a]) cur t
      else insertAux (bef ++ [cur]) a t)
    by_cases hac : outranks a cur
    · rw [if_pos hac]; exact ih _ _ (XInv_move h hac)
    · rw [if_neg hac]; exact ih _ _ (XInv_flush h hac)

/-- The spec's output is sorted whenever the existing queue is. -/
theorem insertSpec_sorted (cur : Req) (l : List Req) (hl : PendingSorted l) :
    PendingSorted (insertSpec cur l) := by
  have h := insertAux_sorted [] cur l (XInv_init cur l hl)
  rw [insertAux_eq_spec [] cur l hl, List.nil_append] at h
  exact h

/-- Input: a newly requested bolus, the fixed queue capacity, plus the
existing pending queue bundled with the proof that it is `PendingSorted`. -/
abbrev QueueRequest := Req × {l : List Req // PendingSorted l}

/-- Output: the updated pending queue, bundled with the proof that it is
still `PendingSorted`. -/
abbrev SortedQueue := {l : List Req // PendingSorted l}

/-- `pumpQueueMC cap` packages `ρ, F, π` into a `MapCodeUnverified`,
parameterized by the fixed capacity `cap`, exactly as `factorialMC'`/
`bubbleSortMC'` are parameterized in `Mapcode.lean`. -/
@[reducible]
def pumpQueueMC (cap : Nat) : MapCodeUnverified where
  I := QueueRequest
  A := SortedQueue
  X := X
  ρ p := ⟨([], p.1, p.2.1), XInv_init p.1 p.2.1 p.2.2⟩
  F := F
  π x := ⟨trimToCap cap (x.val.1 ++ [x.val.2.1]), trimToCap_sorted cap _ x.property.2.1⟩

/-- `pumpQueueMCV cap`, verified against the independent spec
`insertSpec`, with eviction (`trimToCap`) applied uniformly to the output
of both sides.

* `σ x = x.val.2.2.length` (`after`'s length) strictly decreases every step.
* `θ x = trimToCap cap (insertAux x.val.1 x.val.2.1 x.val.2.2)` is the loop
  invariant: equal to the (trimmed) spec at the start (`θ_init`, via
  `insertAux_eq_spec`), preserved by every step (`θ_preserved`, since
  `insertAux`'s recurrence is literally `F`'s own case split and the total
  scanned length `bef.length + 1 + after.length` -- hence whether
  `trimToCap` fires -- never changes across a step), and at the fixpoint
  it is exactly `π` (`θ_final`). -/
@[reducible]
def pumpQueueMCV (cap : Nat) : Mapcode where
  toMapCodeUnverified := pumpQueueMC cap
  f p := ⟨trimToCap cap (insertSpec p.1 p.2.1),
    trimToCap_sorted cap _ (insertSpec_sorted p.1 p.2.1 p.2.2)⟩
  σ x := x.val.2.2.length
  θ x := ⟨trimToCap cap (insertAux x.val.1 x.val.2.1 x.val.2.2),
    trimToCap_sorted cap _ (insertAux_sorted x.val.1 x.val.2.1 x.val.2.2 x.property)⟩
  θ_init i := by
    apply Subtype.ext
    show trimToCap cap (insertAux [] i.1 i.2.1) = trimToCap cap (insertSpec i.1 i.2.1)
    rw [insertAux_eq_spec [] i.1 i.2.1 i.2.2, List.nil_append]
  σ_decreases x hne := by
    obtain ⟨⟨bef, cur, after⟩, h⟩ := x
    match after, h with
    | [], h => exact absurd rfl hne
    | a :: t, h =>
      by_cases hac : outranks a cur
      · show (F ⟨(bef, cur, a :: t), h⟩).val.2.2.length < t.length + 1
        rw [F_move bef cur a t h hac]
        exact Nat.lt_succ_self t.length
      · show (F ⟨(bef, cur, a :: t), h⟩).val.2.2.length < t.length + 1
        rw [F_flush bef cur a t h hac]
        exact Nat.lt_succ_self t.length
  θ_preserved x := by
    apply Subtype.ext
    obtain ⟨⟨bef, cur, after⟩, h⟩ := x
    match after, h with
    | [], h => rfl
    | a :: t, h =>
      by_cases hac : outranks a cur
      · show trimToCap cap (insertAux (F ⟨(bef, cur, a :: t), h⟩).val.1
            (F ⟨(bef, cur, a :: t), h⟩).val.2.1 (F ⟨(bef, cur, a :: t), h⟩).val.2.2)
          = trimToCap cap (insertAux bef cur (a :: t))
        rw [F_move bef cur a t h hac]
        show trimToCap cap (insertAux (bef ++ [a]) cur t) = trimToCap cap (insertAux bef cur (a :: t))
        congr 1
        show insertAux (bef ++ [a]) cur t = if outranks a cur then insertAux (bef ++ [a]) cur t else insertAux (bef ++ [cur]) a t
        rw [if_pos hac]
      · show trimToCap cap (insertAux (F ⟨(bef, cur, a :: t), h⟩).val.1
            (F ⟨(bef, cur, a :: t), h⟩).val.2.1 (F ⟨(bef, cur, a :: t), h⟩).val.2.2)
          = trimToCap cap (insertAux bef cur (a :: t))
        rw [F_flush bef cur a t h hac]
        show trimToCap cap (insertAux (bef ++ [cur]) a t) = trimToCap cap (insertAux bef cur (a :: t))
        congr 1
        show insertAux (bef ++ [cur]) a t = if outranks a cur then insertAux (bef ++ [a]) cur t else insertAux (bef ++ [cur]) a t
        rw [if_neg hac]
  θ_final x hfix := by
    apply Subtype.ext
    obtain ⟨⟨bef, cur, after⟩, h⟩ := x
    match after, h with
    | [], h =>
      show trimToCap cap (insertAux bef cur []) = trimToCap cap (bef ++ [cur])
      rfl
    | a :: t, h =>
      exfalso
      have hlen : (F ⟨(bef, cur, a :: t), h⟩).val.2.2.length = t.length + 1 :=
        congrArg (fun y : X => y.val.2.2.length) hfix
      by_cases hac : outranks a cur
      · rw [F_move bef cur a t h hac] at hlen; simp at hlen
      · rw [F_flush bef cur a t h hac] at hlen; simp at hlen

/-- The verified "insert the requested bolus and, if over capacity, evict
the lowest-priority entry" computation that the pump controller calls
before approving a new pending request. -/
def scheduleBolus (cap : Nat) (req : Req) (l : List Req) (h : PendingSorted l) :
    {r : SortedQueue // r.val = trimToCap cap (insertSpec req l)} :=
  let ⟨r, hr⟩ := (pumpQueueMCV cap).runWithProof (req, ⟨l, h⟩)
  ⟨r, congrArg Subtype.val hr⟩

-- sanity checks
example : PendingSorted [(5, 0), (5, 2), (3, 1)] := ⟨by decide, by decide, by decide⟩
example : PendingSorted ([] : List Req) := True.intro

-- Below capacity: plain sorted insert, no eviction.
#eval (scheduleBolus 5 (4, 3) [(5, 0), (5, 2), (3, 1)] ⟨by decide, by decide, by decide⟩).val.val
-- [(5, 0), (5, 2), (4, 3), (3, 1)]
#guard (scheduleBolus 5 (4, 3) [(5, 0), (5, 2), (3, 1)] ⟨by decide, by decide, by decide⟩).val.val
  = [(5, 0), (5, 2), (4, 3), (3, 1)]

-- At capacity: insert bumps a lower-priority request out of the tail.
#eval (scheduleBolus 3 (4, 3) [(5, 0), (5, 2), (3, 1)] ⟨by decide, by decide, by decide⟩).val.val
-- [(5, 0), (5, 2), (4, 3)]  -- (3, 1) evicted
#guard (scheduleBolus 3 (4, 3) [(5, 0), (5, 2), (3, 1)] ⟨by decide, by decide, by decide⟩).val.val
  = [(5, 0), (5, 2), (4, 3)]

-- New request too low priority to fit: it is itself the one evicted.
#eval (scheduleBolus 3 (1, 9) [(5, 0), (5, 2), (3, 1)] ⟨by decide, by decide, by decide⟩).val.val
-- [(5, 0), (5, 2), (3, 1)]  -- unchanged
#guard (scheduleBolus 3 (1, 9) [(5, 0), (5, 2), (3, 1)] ⟨by decide, by decide, by decide⟩).val.val
  = [(5, 0), (5, 2), (3, 1)]

#eval (scheduleBolus 4 (7, 10) [] True.intro).val.val  -- [(7, 10)]
#guard (scheduleBolus 4 (7, 10) [] True.intro).val.val = [(7, 10)]

end Mapcode.Example.PumpQueue
