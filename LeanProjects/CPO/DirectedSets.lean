/-!
# Directed Sets (CPO notes, §2 and §2.1)

Formalization of Definition 2.1, Example 2.2 and Discussions 2.3–2.5 of
`cpo-notes.pdf`, in plain Lean 4 core (no Mathlib). The few prerequisites
from §1 (posets, upper bounds, least upper bounds) are defined first.
-/

namespace CPO

universe u v

/-! ## Prerequisites (§1) -/

/-- Subsets of `α`, as predicates. -/
def Set (α : Type u) : Type u := α → Prop

namespace Set

variable {α : Type u}

instance : Membership α (Set α) := ⟨fun S x => S x⟩

/-- The whole of `α`. -/
def univ : Set α := fun _ => True

/-- The finite set listing exactly the elements of `l`. -/
def ofList (l : List α) : Set α := fun x => x ∈ l

def union (A B : Set α) : Set α := fun x => x ∈ A ∨ x ∈ B

instance : HasSubset (Set α) := ⟨fun A B => ∀ x, x ∈ A → x ∈ B⟩

/-- `A` is finite if some list enumerates exactly its elements. -/
def IsFinite (A : Set α) : Prop := ∃ l : List α, ∀ x, x ∈ A ↔ x ∈ l  -- DOPE DEFINITION

@[simp] theorem mem_univ (x : α) : x ∈ (univ : Set α) := trivial

@[simp] theorem mem_ofList {x : α} {l : List α} : x ∈ ofList l ↔ x ∈ l := Iff.rfl

@[simp] theorem mem_union {x : α} {A B : Set α} : x ∈ union A B ↔ x ∈ A ∨ x ∈ B := Iff.rfl

end Set

/-- Definition 1.1: a partial order on `P`, as a property of its `≤`. -/
class Poset (P : Type u) [LE P] : Prop where
  le_refl : ∀ x : P, x ≤ x
  le_trans : ∀ x y z : P, x ≤ y → y ≤ z → x ≤ z
  le_antisymm : ∀ x y : P, x ≤ y → y ≤ x → x = y

section Bounds

variable {P : Type u} [LE P]

/-- Definition 1.3: `u` is an upper bound of `S`. -/
def UpperBound (S : Set P) (u : P) : Prop := ∀ x ∈ S, x ≤ u

/-- Definition 1.3: `u` is the least upper bound of `S`. -/
def IsLUB (S : Set P) (u : P) : Prop := UpperBound S u ∧ ∀ v, UpperBound S v → u ≤ v

/-- The least upper bound is unique when it exists (by antisymmetry). -/
theorem IsLUB.unique [Poset P] {S : Set P} {u u' : P} (h : IsLUB S u) (h' : IsLUB S u') :
    u = u' :=
  Poset.le_antisymm u u' (h.2 u' h'.1) (h'.2 u h.1)

end Bounds

/-! ## §2 Directed sets -/

section Directed

variable {P : Type u} [LE P]

/-- Definition 2.1, first form: `S` is non-empty and every finite subset of
`S` (given as a list of its elements) has an upper bound in `S`. -/
def DirectedFin (S : Set P) : Prop :=
  (∃ x, x ∈ S) ∧ ∀ F : List P, (∀ x ∈ F, x ∈ S) → ∃ z ∈ S, ∀ x ∈ F, x ≤ z

/-- Definition 2.1, second ("equivalently") form: `S` is non-empty and any
two elements of `S` have a common upper bound in `S`. -/
def Directed (S : Set P) : Prop :=
  (∃ x, x ∈ S) ∧ ∀ x ∈ S, ∀ y ∈ S, ∃ z ∈ S, x ≤ z ∧ y ≤ z

/-- The two forms of Definition 2.1 agree. Going from pairs to arbitrary
finite subsets uses transitivity, folding the pairwise bound along the list. -/
theorem directed_iff_directedFin [Poset P] (S : Set P) : Directed S ↔ DirectedFin S := by
  constructor
  · intro ⟨hne, hpair⟩
    refine ⟨hne, fun F => ?_⟩
    induction F with
    | nil =>
      intro _
      obtain ⟨x, hx⟩ := hne
      exact ⟨x, hx, fun _ h => nomatch h⟩
    | cons a F ih =>
      intro hF
      obtain ⟨z, hz, hub⟩ := ih (fun x hx => hF x (List.mem_cons_of_mem a hx))
      obtain ⟨w, hw, haw, hzw⟩ := hpair a (hF a List.mem_cons_self) z hz
      refine ⟨w, hw, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact haw
      · exact Poset.le_trans _ _ _ (hub x hx) hzw
  · intro ⟨hne, hfin⟩
    refine ⟨hne, fun x hx y hy => ?_⟩
    have hxy : ∀ v ∈ [x, y], v ∈ S := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hx
      · rw [List.mem_singleton.mp hv]; exact hy
    obtain ⟨z, hz, hub⟩ := hfin [x, y] hxy
    exact ⟨z, hz, hub x (by simp), hub y (by simp)⟩

/-- The non-emptiness clause of `DirectedFin` is redundant: it is the
finite-subset condition applied to the empty subset. -/
theorem directedFin_iff_finBounded (S : Set P) :
    DirectedFin S ↔ ∀ F : List P, (∀ x ∈ F, x ∈ S) → ∃ z ∈ S, ∀ x ∈ F, x ≤ z := by
  constructor
  · exact fun h => h.2
  · intro h
    obtain ⟨z, hz, _⟩ := h [] (fun _ h => nomatch h)
    exact ⟨⟨z, hz⟩, h⟩

/-- A chain: any two elements are comparable. -/
def IsChain (S : Set P) : Prop := ∀ x ∈ S, ∀ y ∈ S, x ≤ y ∨ y ≤ x

/-- Example 2.2 (1): every non-empty chain is directed. -/
theorem IsChain.directed [Poset P] {S : Set P} (hne : ∃ x, x ∈ S) (hc : IsChain S) :
    Directed S := by
  refine ⟨hne, fun x hx y hy => ?_⟩
  rcases hc x hx y hy with h | h
  · exact ⟨y, hy, h, Poset.le_refl y⟩
  · exact ⟨x, hx, Poset.le_refl x, h⟩

end Directed

/-! ### Example 2.2 -/

instance : Poset Nat where
  le_refl := Nat.le_refl
  le_trans := fun _ _ _ => Nat.le_trans
  le_antisymm := fun _ _ => Nat.le_antisymm

/-- Example 2.2 (1): `{0, 1, 2, …} ⊆ ℕ` is a chain, hence directed. -/
theorem nat_isChain : IsChain (Set.univ : Set Nat) :=
  fun x _ y _ => Nat.le_total x y

theorem nat_directed : Directed (Set.univ : Set Nat) :=
  nat_isChain.directed ⟨0, trivial⟩

/-- The power set of `α`, ordered by inclusion. -/
instance {α : Type u} : LE (Set α) := ⟨fun A B => A ⊆ B⟩

instance {α : Type u} : Poset (Set α) where
  le_refl := fun _ _ h => h
  le_trans := fun _ _ _ hAB hBC x h => hBC x (hAB x h)
  le_antisymm := fun _ _ hAB hBA => funext fun x => propext ⟨hAB x, hBA x⟩

/-- The finite subsets of `α`, as a subset of the power set. -/
def finiteSubsets (α : Type u) : Set (Set α) := fun A => A.IsFinite

/-- Example 2.2 (2): the finite subsets of `α` (in particular of `ℕ`),
ordered by `⊆`, are directed: `A ∪ B` is finite and bounds both. -/
theorem finiteSubsets_directed (α : Type u) : Directed (finiteSubsets α) := by
  refine ⟨⟨fun _ => False, [], fun _ => ⟨False.elim, fun h => nomatch h⟩⟩, ?_⟩
  intro A ⟨la, hla⟩ B ⟨lb, hlb⟩
  refine ⟨Set.union A B, ⟨la ++ lb, fun x => ?_⟩, fun x h => Or.inl h, fun x h => Or.inr h⟩
  rw [Set.mem_union, List.mem_append, hla x, hlb x]

theorem finiteSubsets_nat_directed : Directed (finiteSubsets Nat) := finiteSubsets_directed Nat

/-- Componentwise order on pairs. -/
instance {α : Type u} {β : Type v} [LE α] [LE β] : LE (α × β) :=
  ⟨fun p q => p.1 ≤ q.1 ∧ p.2 ≤ q.2⟩

instance {α : Type u} {β : Type v} [LE α] [LE β] [Poset α] [Poset β] : Poset (α × β) where
  le_refl := fun p => ⟨Poset.le_refl p.1, Poset.le_refl p.2⟩
  le_trans := fun _ _ _ h1 h2 =>
    ⟨Poset.le_trans _ _ _ h1.1 h2.1, Poset.le_trans _ _ _ h1.2 h2.2⟩
  le_antisymm := fun p q h1 h2 => by
    obtain ⟨p1, p2⟩ := p
    obtain ⟨q1, q2⟩ := q
    rw [Poset.le_antisymm p1 q1 h1.1 h2.1, Poset.le_antisymm p2 q2 h1.2 h2.2]

/-- Example 2.2 (3): `ℕ × ℕ` with the componentwise order is directed... -/
theorem natProd_directed : Directed (Set.univ : Set (Nat × Nat)) := by
  refine ⟨⟨(0, 0), trivial⟩, fun x _ y _ => ?_⟩
  refine ⟨(max x.1 y.1, max x.2 y.2), trivial, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    show _ ≤ max _ _ <;> omega

/-- ...but not a chain: `(1, 0)` and `(0, 1)` are incomparable. -/
theorem natProd_not_chain : ¬ IsChain (Set.univ : Set (Nat × Nat)) := by
  intro h
  rcases h (1, 0) trivial (0, 1) trivial with h | h
  · exact absurd h.1 (by decide)
  · exact absurd h.2 (by decide)

/-- `{a} ⊆ {b}` forces `a = b`. -/
theorem ofList_singleton_le {α : Type u} {a b : α}
    (h : Set.ofList [a] ≤ Set.ofList [b]) : a = b :=
  List.mem_singleton.mp (h a (by simp))

/-- Example 2.2 (4): `{{1}, {2}}` is not directed (here inside `P(ℕ)`,
which contains `P({1, 2, 3})`): no element of the family bounds both. -/
theorem pair12_not_directed :
    ¬ Directed (Set.ofList [Set.ofList [1], Set.ofList [2]] : Set (Set Nat)) := by
  intro ⟨_, h⟩
  obtain ⟨z, hz, h1, h2⟩ := h (Set.ofList [1]) (by simp) (Set.ofList [2]) (by simp)
  simp only [Set.mem_ofList, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact absurd (ofList_singleton_le h2) (by decide)
  · exact absurd (ofList_singleton_le h1) (by decide)

/-- ...even though `{1, 2}` bounds both in the larger poset. -/
theorem pair12_bounded_outside :
    Set.ofList [1] ≤ Set.ofList [1, 2] ∧ Set.ofList [2] ≤ (Set.ofList [1, 2] : Set Nat) :=
  ⟨fun x h => by simp_all, fun x h => by simp_all⟩

/-! ## §2.1 Why the definition is stated this way -/

section Discussions

variable {P : Type u} [LE P]

/-- `S` has a greatest element. -/
def HasGreatest (S : Set P) : Prop := ∃ g ∈ S, UpperBound S g

/-- Discussion 2.3: asking *every* subset of `S` (not just every finite one)
to have an upper bound in `S` is the same as asking `S` to have a greatest
element. -/
theorem allSubsetsBounded_iff_hasGreatest (S : Set P) :
    (∀ T : Set P, T ⊆ S → ∃ z ∈ S, UpperBound T z) ↔ HasGreatest S := by
  constructor
  · intro h
    exact h S (fun _ hx => hx)
  · intro ⟨g, hg, hub⟩ T hT
    exact ⟨g, hg, fun x hx => hub x (hT x hx)⟩

/-- A set with a greatest element is directed, so the strong variant is a
special case of the real definition. -/
theorem HasGreatest.directed [Poset P] {S : Set P} (h : HasGreatest S) : Directed S := by
  obtain ⟨g, hg, hub⟩ := h
  exact ⟨⟨g, hg⟩, fun x hx y hy => ⟨g, hg, hub x hx, hub y hy⟩⟩

/-- Discussions 2.3 / 2.5: `ℕ` is directed but has no greatest element, so
the strong variant is strictly stronger than Definition 2.1. -/
theorem nat_not_hasGreatest : ¬ HasGreatest (Set.univ : Set Nat) := by
  intro ⟨g, _, hub⟩
  have := hub (g + 1) trivial
  omega

/-- The weakened variant of Discussion 2.4: pairwise upper bounds may lie
anywhere in the ambient poset `P`, not necessarily in `S`. -/
def WeaklyDirected (S : Set P) : Prop :=
  (∃ x, x ∈ S) ∧ ∀ x ∈ S, ∀ y ∈ S, ∃ z, x ≤ z ∧ y ≤ z

theorem Directed.weaklyDirected {S : Set P} (h : Directed S) : WeaklyDirected S := by
  refine ⟨h.1, fun x hx y hy => ?_⟩
  obtain ⟨z, _, hxz, hyz⟩ := h.2 x hx y hy
  exact ⟨z, hxz, hyz⟩

end Discussions

/-- Discussion 2.4: in a power set *every* non-empty family is weakly
directed (union bounds any pair), so the weakened definition is vacuous. -/
theorem powerset_weaklyDirected {α : Type u} (S : Set (Set α)) (hne : ∃ A, A ∈ S) :
    WeaklyDirected S :=
  ⟨hne, fun A _ B _ => ⟨Set.union A B, fun _ h => Or.inl h, fun _ h => Or.inr h⟩⟩

/-- The family `{{1}, {2}, {3}}` of Discussion 2.4. -/
def singletons123 : Set (Set Nat) :=
  Set.ofList [Set.ofList [1], Set.ofList [2], Set.ofList [3]]

/-- Discussion 2.4: `{{1}, {2}, {3}}` is weakly directed... -/
theorem singletons123_weaklyDirected : WeaklyDirected singletons123 :=
  powerset_weaklyDirected _ ⟨Set.ofList [1], by simp [singletons123]⟩

/-- ...but not directed: no member of the family bounds `{1}` and `{2}`. -/
theorem singletons123_not_directed : ¬ Directed singletons123 := by
  intro ⟨_, h⟩
  obtain ⟨z, hz, h1, h2⟩ :=
    h (Set.ofList [1]) (by simp [singletons123]) (Set.ofList [2]) (by simp [singletons123])
  simp only [singletons123, Set.mem_ofList, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact absurd (ofList_singleton_le h2) (by decide)
  · exact absurd (ofList_singleton_le h1) (by decide)
  · exact absurd (ofList_singleton_le h1) (by decide)

/-- Discussion 2.5: if a directed set has a greatest element `g`, then `g`
is its least upper bound, so the limit is already inside `S`. -/
theorem HasGreatest.isLUB {P : Type u} [LE P] {S : Set P} {g : P} (hg : g ∈ S)
    (hub : UpperBound S g) : IsLUB S g :=
  ⟨hub, fun _ hv => hv g hg⟩

/-! ### Discussion 2.5: the limit of `{0, 1, 2, …}` lies outside the set

`ℕ` itself has no upper bound for `{0, 1, 2, …}`. Adding a top `ω` gives a
poset where the lub exists and lies outside the directed set. -/

theorem nat_no_upperBound : ¬ ∃ u, UpperBound (Set.univ : Set Nat) u := by
  intro ⟨u, hu⟩
  have := hu (u + 1) trivial
  omega

/-- `ℕ ∪ {ω}`, with `ω` above every natural number. -/
inductive NatW where
  | fin (n : Nat)
  | ω

namespace NatW

def le : NatW → NatW → Prop
  | fin a, fin b => a ≤ b
  | _, ω => True
  | ω, fin _ => False

instance : LE NatW := ⟨le⟩

theorem le_refl' : ∀ x : NatW, le x x
  | fin a => Nat.le_refl a
  | ω => trivial

theorem le_trans' : ∀ x y z : NatW, le x y → le y z → le x z
  | fin _, fin _, fin _, h1, h2 => Nat.le_trans h1 h2
  | fin _, _, ω, _, _ => trivial
  | ω, _, ω, _, _ => trivial
  | _, ω, fin _, _, h2 => h2.elim
  | ω, fin _, fin _, h1, _ => h1.elim

theorem le_antisymm' : ∀ x y : NatW, le x y → le y x → x = y
  | fin _, fin _, h1, h2 => by rw [Nat.le_antisymm h1 h2]
  | ω, ω, _, _ => rfl
  | fin _, ω, _, h => h.elim
  | ω, fin _, h, _ => h.elim

instance : Poset NatW where
  le_refl := le_refl'
  le_trans := le_trans'
  le_antisymm := le_antisymm'

/-- The copy of `{0, 1, 2, …}` inside `NatW`. -/
def finite : Set NatW := fun x => ∃ n, x = fin n

theorem finite_directed : Directed finite := by
  refine ⟨⟨fin 0, 0, rfl⟩, ?_⟩
  intro x ⟨a, ha⟩ y ⟨b, hb⟩
  subst ha; subst hb
  exact ⟨fin (max a b), ⟨_, rfl⟩,
    show a ≤ max a b by omega, show b ≤ max a b by omega⟩

theorem finite_not_hasGreatest : ¬ HasGreatest finite := by
  intro ⟨g, ⟨n, hn⟩, hub⟩
  subst hn
  have : n + 1 ≤ n := hub (fin (n + 1)) ⟨_, rfl⟩
  omega

/-- The lub of `{0, 1, 2, …}` is `ω`... -/
theorem finite_isLUB_ω : IsLUB finite ω := by
  refine ⟨fun x _ => by cases x <;> trivial, fun v hv => ?_⟩
  cases v with
  | ω => trivial
  | fin n =>
    have : n + 1 ≤ n := hv (fin (n + 1)) ⟨_, rfl⟩
    omega

/-- ...which lies outside the directed set. -/
theorem ω_not_mem_finite : ω ∉ finite := fun ⟨_, h⟩ => nomatch h

end NatW

/-! ### Discussion 2.5: Kleene iterates form a directed set -/

/-- `iter f n x = fⁿ(x)`. -/
def iter {P : Type u} (f : P → P) : Nat → P → P
  | 0, x => x
  | n + 1, x => f (iter f n x)

section Kleene

variable {P : Type u} [LE P] [Poset P]

def Monotone (f : P → P) : Prop := ∀ x y, x ≤ y → f x ≤ f y

/-- The iterates `b, f b, f² b, …`. -/
def iterates (f : P → P) (b : P) : Set P := fun x => ∃ n, x = iter f n b

omit [Poset P] in
theorem iter_le_succ {f : P → P} (hf : Monotone f) {b : P} (hb : b ≤ f b) :
    ∀ n, iter f n b ≤ iter f (n + 1) b
  | 0 => hb
  | n + 1 => hf _ _ (iter_le_succ hf hb n)

theorem iter_mono {f : P → P} (hf : Monotone f) {b : P} (hb : b ≤ f b) {n m : Nat}
    (h : n ≤ m) : iter f n b ≤ iter f m b := by
  induction m with
  | zero =>
    rw [Nat.le_zero.mp h]; exact Poset.le_refl _
  | succ m ih =>
    rcases Nat.lt_or_ge n (m + 1) with hlt | hge
    · exact Poset.le_trans _ _ _ (ih (by omega)) (iter_le_succ hf hb m)
    · rw [Nat.le_antisymm h hge]; exact Poset.le_refl _

/-- For monotone `f` and `b ≤ f b` (e.g. `b = ⊥`), the iterates
`b ≤ f b ≤ f² b ≤ ⋯` form a chain... -/
theorem iterates_isChain {f : P → P} (hf : Monotone f) {b : P} (hb : b ≤ f b) :
    IsChain (iterates f b) := by
  intro x ⟨n, hn⟩ y ⟨m, hm⟩
  subst hn; subst hm
  rcases Nat.le_total n m with h | h
  · exact Or.inl (iter_mono hf hb h)
  · exact Or.inr (iter_mono hf hb h)

/-- ...and hence a directed set. -/
theorem iterates_directed {f : P → P} (hf : Monotone f) {b : P} (hb : b ≤ f b) :
    Directed (iterates f b) :=
  (iterates_isChain hf hb).directed ⟨b, 0, rfl⟩

end Kleene

end CPO
