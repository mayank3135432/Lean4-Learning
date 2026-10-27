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
# Q1 (Set 2): Airspace Slot Admission Control via `Mapcode` - SOLUTION

SOLUTION FILE: every `sorry` from `Q1_Set2.lean` is filled in below.

**Problem (drone-corridor admission-control safety).** A narrow shared
airspace corridor processes incoming reservation *requests* one at a time,
in the order they arrive. A request `(lo, hi)` is a *closed, inclusive*
range of ticks during which some drone wants to hold the corridor. Unlike
a scheduler that *merges* overlapping requests into one bigger window
(that was Set 1's problem), an admission-control service **never
modifies** a request: for each one, in order, it either

* **ACCEPTS** it, if it does not conflict with the most recently accepted
  request (`cur`) - i.e. its start tick is `≥ cur`'s end tick (touching
  exactly at `cur`'s end tick is fine: the new drone may enter the
  corridor the instant the previous one leaves it), or
* **REJECTS** it outright (the request is simply dropped - no merging, no
  modification of anything already accepted), if it would overlap `cur`.

This is the classic *activity-selection* greedy algorithm, not interval
merging: the output is always a **subset** of the original requests (in
their original relative order), never a request that was reshaped by
combining it with another. The safety requirement the admission-control
service must certify is that the accepted requests, taken together, are
still pairwise non-overlapping (`ClearanceSafe` below) - the corridor
safety case for "never clear two aircraft into the same point of the
corridor at the same tick."

**Refinement types.**
* Input: `{l : List (Nat × Nat) // ∀ p ∈ l, p.1 ≤ p.2}` - the raw list of
  requests, in arrival order, bundled with the proof that every single
  request is individually well-formed (`lo ≤ hi`). Unlike Set 1, the
  *list itself* is not required to already be sorted/disjoint - the whole
  point of admission control is to carve a safe subset out of a
  **conflicting** stream of requests.
* State: `{s : List Ivl × Option Ivl × List Ivl // ClearanceSafe
  (s.1 ++ optList s.2.1) ∧ (s.2.1 = none → s.1 = []) ∧ (∀ p ∈ s.2.2, p.1 ≤
  p.2)}` - a triple `(accepted, lastAccepted?, remaining)`. `accepted` is
  every ACCEPT decision made so far *except* the most recent one, which is
  held in `lastAccepted?` until either another ACCEPT flushes it into
  `accepted` or the run finishes and `π` appends it. The refinement type
  bakes in, exactly as `factorialMC'` does with `k ≤ n`, that the already-
  decided output `accepted ++ [lastAccepted?]` is *always* `ClearanceSafe`
  - every value of `X` is well-formed by construction, and every step of
  `F` must (and does, via `clearanceSafe_snoc`) re-derive this safety fact
  for the newly-extended output.

**Independent spec.** `selectSpec` is a direct, from-scratch recursive
definition of "scan the requests, accepting/rejecting greedily" over the
raw list - it shares no code with the Mapcode `F` below (it never touches
the `(accepted, lastAccepted?, remaining)` triple shape at all). `selectAux2`
is a *second*, separate function that mirrors `F`'s one-step structure
exactly (same `accepted`/`lastAccepted?`/`remaining` shape); it is used
only to state the loop invariant `θ`, and is proved equal to `selectSpec`
by `selectAux2_eq_spec` (ordinary instructor-grade induction, given); this
is what makes `θ_init` trivial while keeping `f` a genuinely independent
reference implementation of the admission rule.

**Tactics:** use whatever gets you there - `simp`, `omega`, `induction`,
`cases`, all fair game. Only `sorry`/`admit`/`native_decide` and leaving a
search tactic (`exact?`/`apply?`/`simp?`/`rw?`) in your submission are
banned.

Replace each `sorry` below. Change nothing before the `:=`.
-/

namespace Mapcode.Example.SlotAdmission

/-- A corridor reservation request/acceptance is a pair `(lo, hi)`: first
and last tick (inclusive) of the requested/cleared window. -/
abbrev Ivl := Nat × Nat

/-- `optList o` is `[]` if `o = none`, `[x]` if `o = some x`. -/
def optList : Option Ivl → List Ivl
  | none => []
  | some x => [x]

/-- Sorted, pairwise non-overlapping, every window individually valid
(`lo ≤ hi`); consecutive accepted windows may *abut* (`hi ≤ lo'`,
non-strict - unlike Set 1's strict `hi < lo'`, since the admission rule
below allows a new request to start exactly when the last accepted one
ends) but never overlap. This is the corridor's "no two drones ever
cleared into the same point at the same tick" safety property, stated
over the *accepted-output* list (not, as in Set 1, over the remaining
unscanned input). -/
@[reducible]
def ClearanceSafe : List Ivl → Prop
  | [] => True
  | [x] => x.1 ≤ x.2
  | p :: q :: t => p.1 ≤ p.2 ∧ p.2 ≤ q.1 ∧ ClearanceSafe (q :: t)

/-- **Independent reference spec**: greedy activity selection by direct
recursion over the raw request list, threading the most-recently-accepted
window (`last`) purely to decide the next accept/reject. Does not share
any code with `F` below. -/
def selectAux : Option Ivl → List Ivl → List Ivl
  | _, [] => []
  | none, r :: t => r :: selectAux (some r) t
  | some L, r :: t =>
      if r.1 < L.2 then selectAux (some L) t else r :: selectAux (some r) t

def selectSpec (reqs : List Ivl) : List Ivl := selectAux none reqs

/-- One-pass accumulator version, structured exactly like the Mapcode step
`F` below (`accepted`/`lastAccepted?`/`remaining`); used only to state
`θ`. Flushes the pending `last` into `bef` whenever a *new* request is
accepted (mirroring `F` exactly), and appends whatever is left pending at
the end. -/
def selectAux2 : List Ivl → Option Ivl → List Ivl → List Ivl
  | bef, last, [] => bef ++ optList last
  | bef, none, r :: t => selectAux2 bef (some r) t
  | bef, some L, r :: t =>
      if r.1 < L.2 then selectAux2 bef (some L) t else selectAux2 (bef ++ [L]) (some r) t

/-! ### Instructor-grade infrastructure (given; not a student obligation) -/

/-- `(l ++ [a]).getLast? = some a`, a routine fact about `List.getLast?`. -/
theorem getLast?_concat : ∀ (l : List Ivl) (a : Ivl), (l ++ [a]).getLast? = some a
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: y :: rest, a => getLast?_concat (y :: rest) a

/-- The STUDENT fills this in (the refinement-type "invariant-preservation
side-condition"): appending a freshly-accepted window `x` onto a
`ClearanceSafe` output list `l` keeps the result `ClearanceSafe`, provided
`x` is itself valid and does not start before `l`'s last window ends (if
`l` is nonempty). Used inline by `F` below (via `XInv_accept`) to
re-certify the safety invariant every time a pending `lastAccepted?` is
flushed into the output and replaced by a new one. -/
theorem clearanceSafe_snoc : ∀ (l : List Ivl) (x : Ivl), x.1 ≤ x.2 →
    (match l.getLast? with | none => True | some y => y.2 ≤ x.1) →
    ClearanceSafe l → ClearanceSafe (l ++ [x])
  | [], _, hx, _, _ => hx
  | [_], _, hx, hbound, hl => ⟨hl, hbound, hx⟩
  | _ :: _ :: _, x, hx, hbound, hl =>
      ⟨hl.1, hl.2.1, clearanceSafe_snoc _ x hx hbound hl.2.2⟩

theorem XInv_first (bef : List Ivl) (r : Ivl) (t : List Ivl)
    (h : ClearanceSafe (bef ++ optList none) ∧ ((none : Option Ivl) = none → bef = []) ∧
      (∀ p ∈ r :: t, p.1 ≤ p.2)) :
    ClearanceSafe (bef ++ optList (some r)) ∧ (some r = none → bef = []) ∧ (∀ p ∈ t, p.1 ≤ p.2) := by
  have hbef : bef = [] := h.2.1 rfl
  subst hbef
  exact ⟨h.2.2 r List.mem_cons_self, fun hc => absurd hc (by simp),
    fun p hp => h.2.2 p (List.mem_cons_of_mem r hp)⟩

theorem XInv_reject (bef : List Ivl) (lo hi : Nat) (r : Ivl) (t : List Ivl)
    (h : ClearanceSafe (bef ++ optList (some (lo, hi))) ∧ (some (lo, hi) = none → bef = []) ∧
      (∀ p ∈ r :: t, p.1 ≤ p.2)) :
    ClearanceSafe (bef ++ optList (some (lo, hi))) ∧ (some (lo, hi) = none → bef = []) ∧
      (∀ p ∈ t, p.1 ≤ p.2) :=
  ⟨h.1, fun hc => absurd hc (by simp), fun p hp => h.2.2 p (List.mem_cons_of_mem r hp)⟩

theorem XInv_accept (bef : List Ivl) (lo hi : Nat) (r : Ivl) (t : List Ivl)
    (h : ClearanceSafe (bef ++ optList (some (lo, hi))) ∧ (some (lo, hi) = none → bef = []) ∧
      (∀ p ∈ r :: t, p.1 ≤ p.2))
    (hr : ¬ r.1 < hi) :
    ClearanceSafe ((bef ++ [(lo, hi)]) ++ optList (some r)) ∧
      (some r = none → bef ++ [(lo, hi)] = []) ∧ (∀ p ∈ t, p.1 ≤ p.2) := by
  refine ⟨?_, fun hc => absurd hc (by simp), fun p hp => h.2.2 p (List.mem_cons_of_mem r hp)⟩
  have hx : r.1 ≤ r.2 := h.2.2 r List.mem_cons_self
  have hbound' : hi ≤ r.1 := Nat.not_lt.mp hr
  have hbound : (match (bef ++ [(lo, hi)]).getLast? with | none => True | some y => y.2 ≤ r.1) := by
    rw [getLast?_concat]; exact hbound'
  exact clearanceSafe_snoc (bef ++ [(lo, hi)]) r hx hbound h.1

/-! ### State type and step function (given) -/

/-- State: `(accepted, lastAccepted?, remaining)`. `accepted` is every
accept decision except the most recent, which sits in `lastAccepted?`
until flushed; `remaining` is the un-scanned tail of the request list. -/
abbrev XTriple := List Ivl × Option Ivl × List Ivl

/-- The refinement-type invariant carried by every value of `X`: the
already-decided output is `ClearanceSafe`, `lastAccepted? = none` only
while nothing has been accepted yet, and every still-unscanned request is
individually valid. -/
def XInv (s : XTriple) : Prop :=
  ClearanceSafe (s.1 ++ optList s.2.1) ∧ (s.2.1 = none → s.1 = []) ∧ (∀ p ∈ s.2.2, p.1 ≤ p.2)

abbrev X := {s : XTriple // XInv s}

/-- One step: look at the head request `r` of `remaining`.
* If nothing has been accepted yet (`lastAccepted? = none`), `r` is
  accepted unconditionally: it becomes the new `lastAccepted?`.
* Else (`lastAccepted? = some (lo, hi)`): if `r` starts before `hi` (they
  overlap), `r` is **rejected** - dropped, nothing else changes. Otherwise
  `r` is **accepted**: the old `lastAccepted?` is flushed into `accepted`,
  and `r` becomes the new `lastAccepted?`.
In every branch `remaining` shrinks by exactly one element, and
`clearanceSafe_snoc` (via `XInv_accept`) re-certifies the safety invariant
on acceptance. -/
def F (x : X) : X :=
  match x with
  | ⟨(bef, last, []), h⟩ => ⟨(bef, last, []), h⟩
  | ⟨(bef, none, r :: t), h⟩ => ⟨(bef, some r, t), XInv_first bef r t h⟩
  | ⟨(bef, some (lo, hi), r :: t), h⟩ =>
      if hr : r.1 < hi then
        ⟨(bef, some (lo, hi), t), XInv_reject bef lo hi r t h⟩
      else
        ⟨(bef ++ [(lo, hi)], some r, t), XInv_accept bef lo hi r t h hr⟩

/-- Unfolding equations for `F`, one per branch (given, direct
consequences of `rfl`/`dif_pos`/`dif_neg` - the student uses these, not
the raw `if`s). -/
theorem F_nil (bef : List Ivl) (last : Option Ivl) (h : XInv (bef, last, [])) :
    F ⟨(bef, last, []), h⟩ = ⟨(bef, last, []), h⟩ := rfl

theorem F_first (bef : List Ivl) (r : Ivl) (t : List Ivl) (h : XInv (bef, none, r :: t)) :
    F ⟨(bef, none, r :: t), h⟩ = ⟨(bef, some r, t), XInv_first bef r t h⟩ := rfl

theorem F_reject (bef : List Ivl) (lo hi : Nat) (r : Ivl) (t : List Ivl)
    (h : XInv (bef, some (lo, hi), r :: t)) (hr : r.1 < hi) :
    F ⟨(bef, some (lo, hi), r :: t), h⟩ = ⟨(bef, some (lo, hi), t), XInv_reject bef lo hi r t h⟩ :=
  dif_pos hr

theorem F_accept (bef : List Ivl) (lo hi : Nat) (r : Ivl) (t : List Ivl)
    (h : XInv (bef, some (lo, hi), r :: t)) (hr : ¬ r.1 < hi) :
    F ⟨(bef, some (lo, hi), r :: t), h⟩ =
      ⟨(bef ++ [(lo, hi)], some r, t), XInv_accept bef lo hi r t h hr⟩ :=
  dif_neg hr

/-- Correctness bridge: the one-pass accumulator `selectAux2` agrees with
the independent spec `selectAux`/`selectSpec`. Ordinary
induction/`simp`/`omega` - this is instructor infrastructure, not one of
the four student obligations. (Notice this holds with no extra hypothesis
about `rem` at all - admission control's local accept/reject rule is
correct regardless of input order, unlike Set 1's merge.) -/
theorem selectAux2_eq_spec (bef : List Ivl) (last : Option Ivl) (rem : List Ivl) :
    selectAux2 bef last rem = bef ++ optList last ++ selectAux last rem := by
  induction rem generalizing bef last with
  | nil => show bef ++ optList last = bef ++ optList last ++ []; simp
  | cons r t ih =>
    cases last with
    | none =>
      show selectAux2 bef (some r) t = bef ++ optList (none : Option Ivl) ++ (r :: selectAux (some r) t)
      rw [ih bef (some r)]
      simp [optList]
    | some L =>
      show (if r.1 < L.2 then selectAux2 bef (some L) t else selectAux2 (bef ++ [L]) (some r) t)
         = bef ++ optList (some L) ++ (if r.1 < L.2 then selectAux (some L) t else r :: selectAux (some r) t)
      by_cases hr : r.1 < L.2
      · rw [if_pos hr, if_pos hr, ih bef (some L)]
      · rw [if_neg hr, if_neg hr, ih (bef ++ [L]) (some r)]
        simp [optList, List.append_assoc]

/-- Running the accumulator from any invariant-respecting state yields a
`ClearanceSafe` output; this is what lets `θ` and `f` land in `A`. -/
theorem selectAux2_safe (bef : List Ivl) (last : Option Ivl) (rem : List Ivl)
    (h : XInv (bef, last, rem)) : ClearanceSafe (selectAux2 bef last rem) := by
  induction rem generalizing bef last with
  | nil => exact h.1
  | cons r t ih =>
    rcases last with _ | ⟨lo, hi⟩
    · exact ih bef (some r) (XInv_first bef r t h)
    · show ClearanceSafe (if r.1 < hi then selectAux2 bef (some (lo, hi)) t
          else selectAux2 (bef ++ [(lo, hi)]) (some r) t)
      by_cases hr : r.1 < hi
      · rw [if_pos hr]; exact ih _ _ (XInv_reject bef lo hi r t h)
      · rw [if_neg hr]; exact ih _ _ (XInv_accept bef lo hi r t h hr)

/-- The spec's output is `ClearanceSafe` for any list of valid requests. -/
theorem selectSpec_safe (l : List Ivl) (hl : ∀ p ∈ l, p.1 ≤ p.2) :
    ClearanceSafe (selectSpec l) := by
  have h := selectAux2_safe [] none l ⟨True.intro, fun _ => rfl, hl⟩
  rw [selectAux2_eq_spec] at h
  simp only [optList, List.nil_append] at h
  exact h

/-- `ClearanceSafe` refines "every window is valid": a safe output list is
in particular a list of well-formed windows. -/
theorem clearanceSafe_valid : ∀ (l : List Ivl), ClearanceSafe l → ∀ p ∈ l, p.1 ≤ p.2
  | [], _, _, hp => absurd hp (by simp)
  | [_], h, _, hp => by rw [List.mem_singleton.mp hp]; exact h
  | _ :: y :: t, h, p, hp => by
      rcases List.mem_cons.mp hp with hp | hp
      · rw [hp]; exact h.1
      · exact clearanceSafe_valid (y :: t) h.2.2 p hp

/-- Input: the raw request list, in arrival order, bundled with the proof
that every request is individually valid (`lo ≤ hi`). Unlike Set 1, no
sortedness/disjointness is assumed - admission control exists precisely
to carve a safe subset out of a possibly-conflicting stream. -/
abbrev ReqInput := {l : List Ivl // ∀ p ∈ l, p.1 ≤ p.2}

/-- Output: the accepted windows, bundled with the proof that they are
sorted, pairwise non-overlapping and individually valid (`ClearanceSafe`,
which implies `∀ p ∈ l, p.1 ≤ p.2` by `clearanceSafe_valid`). -/
abbrev SafeOutput := {l : List Ivl // ClearanceSafe l}

/-- `admitMC` packages `ρ, F, π` into a `MapCodeUnverified`. -/
@[reducible]
def admitMC : MapCodeUnverified where
  I := ReqInput
  A := SafeOutput
  X := X
  ρ l := ⟨([], none, l.1), ⟨True.intro, fun _ => rfl, l.2⟩⟩
  F := F
  π x := ⟨x.val.1 ++ optList x.val.2.1, x.property.1⟩

/-- `admitMCV`, verified against the independent spec `selectSpec`.

* `σ x = x.val.2.2.length` (`remaining`'s length) strictly decreases every step.
* `θ x = selectAux2 x.val.1 x.val.2.1 x.val.2.2` is the loop invariant,
  proved equal to the spec at the start (`θ_init`, via
  `selectAux2_eq_spec`), by every step (`θ_preserved`), and at the
  fixpoint (`θ_final`). It is safe by `selectAux2_safe`. -/
@[reducible]
def admitMCV : Mapcode where
  toMapCodeUnverified := admitMC
  f l := ⟨selectSpec l.val, selectSpec_safe l.val l.property⟩
  σ x := x.val.2.2.length
  θ x := ⟨selectAux2 x.val.1 x.val.2.1 x.val.2.2,
    selectAux2_safe x.val.1 x.val.2.1 x.val.2.2 x.property⟩
  θ_init l := by
    apply Subtype.ext
    show selectAux2 [] none l.val = selectSpec l.val
    have h := selectAux2_eq_spec [] none l.val
    simp [optList] at h
    exact h
  σ_decreases := by
    intro x hne
    rcases x with ⟨⟨bef, last, l⟩, h⟩
    rcases l with _ | ⟨r, t⟩
    · exact absurd (F_nil bef last h) hne
    · rcases last with _ | ⟨lo, hi⟩
      · have heq := F_first bef r t h
        simp [heq]
      · rcases Nat.lt_or_ge r.1 hi with hr | hr
        · have heq := F_reject bef lo hi r t h hr
          simp [heq]
        · have hr' : ¬ r.1 < hi := Nat.not_lt.mpr hr
          have heq := F_accept bef lo hi r t h hr'
          simp [heq]
  θ_preserved := by
    intro x
    apply Subtype.ext
    rcases x with ⟨⟨bef, last, l⟩, h⟩
    rcases l with _ | ⟨r, t⟩
    · exact congrArg (fun y : X => selectAux2 y.val.1 y.val.2.1 y.val.2.2) (F_nil bef last h)
    · rcases last with _ | ⟨lo, hi⟩
      · have heq := F_first bef r t h
        have h1 := congrArg (fun y : X => selectAux2 y.val.1 y.val.2.1 y.val.2.2) heq
        have h2 : selectAux2 bef none (r :: t) = selectAux2 bef (some r) t := rfl
        exact h1.trans h2.symm
      · rcases Nat.lt_or_ge r.1 hi with hr | hr
        · have heq := F_reject bef lo hi r t h hr
          have h1 := congrArg (fun y : X => selectAux2 y.val.1 y.val.2.1 y.val.2.2) heq
          have h2 : selectAux2 bef (some (lo, hi)) (r :: t) = selectAux2 bef (some (lo, hi)) t := by
            simp [selectAux2, hr]
          exact h1.trans h2.symm
        · have hr' : ¬ r.1 < hi := Nat.not_lt.mpr hr
          have heq := F_accept bef lo hi r t h hr'
          have h1 := congrArg (fun y : X => selectAux2 y.val.1 y.val.2.1 y.val.2.2) heq
          have h2 : selectAux2 bef (some (lo, hi)) (r :: t) =
              selectAux2 (bef ++ [(lo, hi)]) (some r) t := by
            simp [selectAux2, hr']
          exact h1.trans h2.symm
  θ_final := by
    intro x hfix
    rcases x with ⟨⟨bef, last, l⟩, h⟩
    rcases l with _ | ⟨r, t⟩
    · rfl
    · rcases last with _ | ⟨lo, hi⟩
      · have heq := F_first bef r t h
        have e := congrArg Subtype.val (heq.symm.trans hfix)
        have hlen : t.length = (r :: t).length := congrArg (fun p : XTriple => p.2.2.length) e
        simp at hlen
      · rcases Nat.lt_or_ge r.1 hi with hr | hr
        · have heq := F_reject bef lo hi r t h hr
          have e := congrArg Subtype.val (heq.symm.trans hfix)
          have hlen : t.length = (r :: t).length := congrArg (fun p : XTriple => p.2.2.length) e
          simp at hlen
        · have hr' : ¬ r.1 < hi := Nat.not_lt.mpr hr
          have heq := F_accept bef lo hi r t h hr'
          have e := congrArg Subtype.val (heq.symm.trans hfix)
          have hlen : t.length = (r :: t).length := congrArg (fun p : XTriple => p.2.2.length) e
          simp at hlen

/-- The verified "scan requests and admit a maximal conflict-free subset"
computation the corridor's admission-control service calls on an incoming
stream of requests. -/
def admitClearances (reqs : List Ivl) (h : ∀ p ∈ reqs, p.1 ≤ p.2) :
    {r : SafeOutput // r.val = selectSpec reqs} :=
  let ⟨r, hr⟩ := admitMCV.runWithProof ⟨reqs, h⟩
  ⟨r, congrArg Subtype.val hr⟩

-- sanity checks
#eval (admitClearances [(1,4),(2,6),(5,7),(8,10)] (by decide)).val.val
-- [(1, 4), (5, 7), (8, 10)]  ((2,6) rejected: overlaps (1,4))
#guard (admitClearances [(1,4),(2,6),(5,7),(8,10)] (by decide)).val.val
  = [(1, 4), (5, 7), (8, 10)]

#eval (admitClearances [(0,5),(1,2),(2,3)] (by decide)).val.val
-- [(0, 5)]  (both later requests overlap the first accepted window)
#guard (admitClearances [(0,5),(1,2),(2,3)] (by decide)).val.val = [(0, 5)]

#eval (admitClearances [(0,3),(3,6)] (by decide)).val.val
-- [(0, 3), (3, 6)]  (touching at tick 3 is allowed - not a conflict)
#guard (admitClearances [(0,3),(3,6)] (by decide)).val.val = [(0, 3), (3, 6)]

#eval (admitClearances ([] : List Ivl) (by decide)).val.val  -- []
#guard (admitClearances ([] : List Ivl) (by decide)).val.val = []

end Mapcode.Example.SlotAdmission
