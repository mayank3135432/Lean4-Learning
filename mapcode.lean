-- Graph representation: Adjacency list where index is the node ID.
abbrev Graph := Array (List Nat)

-- The generic MapCodeUnverified structure, as provided in the sources [23, 25].
-- It defines how to run an unverified mapcode machine.
structure MapCodeUnverified (I : Type u) (A : Type v) (X : Type w) [DecidableEq X] where
  ρ : I → X
  F : X → X
  π : X → A

namespace MapCodeUnverified
variable {I : Type u} {A : Type v} {X : Type w} [DecidableEq X]

-- The `runTillFix` function, which iterates `F` until a fixed point is reached [23].
-- Marked as `partial` because termination is not proven at this unverified level.
partial def runTillFix (m : MapCodeUnverified I A X) (x : X) : X :=
  let x' := m.F x
  if x' = x then x else m.runTillFix x'

-- The `run` function, which orchestrates the Mapcode execution [23].
def run (m : MapCodeUnverified I A X) : I → A :=
  m.π ∘ m.runTillFix ∘ m.ρ
end MapCodeUnverified

-- The generic Mapcode (verified) structure, extending MapCodeUnverified [26, 27].
-- It includes components for formal verification: specification, bound function, invariant, and their proofs.
structure Mapcode (I : Type u) (A : Type v) (X : Type w) [DecidableEq X] extends MapCodeUnverified I A X where
  f : I → A -- Specification map [26, 27]
  σ : X → Nat -- Bound function for termination [26, 27]
  θ : X → A -- Invariant function [26, 27]

  wf: -- Well-foundedness condition (proof that σ decreases) [14, 26]
    ∀ x : X, (F x ≠ x) → σ (F x) < σ x

  invariant : -- Invariant properties (initial, preservation, agreement at fixed points) [14, 26]
    (∀ i : I, θ (ρ i) = f i) -- Initial condition
    ∧ (∀ x : X, θ (F x) = θ x) -- Preservation
    ∧ (∀ x : X, (F x = x) → θ x = π x) -- Agreement at fixed points

namespace Mapcode
variable {I : Type u} {A : Type v} {X : Type w} [DecidableEq X]

-- `runTillFix` with invariant for verified Mapcode, returning the fixed point along with a proof of invariant preservation [14, 24].
def runTillFix (m : Mapcode I A X) (x : X) : {xFix: X // m.F xFix = xFix ∧ (m.θ xFix = m.θ x)} :=
  let x' := (m.F x)
  if hx : x' = x then
    ⟨ x, ⟨hx, rfl⟩ ⟩
  else
    let ⟨xf, ⟨hfix, hθ⟩⟩ := m.runTillFix x'
    ⟨xf, ⟨ hfix,
      hθ.trans (m.invariant.right.left x) ⟩⟩
  termination_by (m.σ x) -- Termination is guaranteed by the bound function σ [24, 28]
  decreasing_by
    simp
    apply m.wf
    intro h
    contradiction

-- `runWithProof` for verified Mapcode, returning a result along with a proof of its correctness [24, 28].
def runWithProof (m : Mapcode I A X) (i : I) : { a : A // a = m.f i } :=
  let x₀ := m.ρ i
  let ⟨ xout, ⟨hFix, hθ⟩ ⟩ := m.runTillFix x₀
  let result := m.π xout
  ⟨ result, by
    have hInit : m.θ x₀ = m.f i := by
      exact m.invariant.left i
    have hFix_prop : m.F xout = xout → m.θ xout = result := by
      apply m.invariant.right.right
    simp_all
  ⟩
end Mapcode

namespace BFSMapcodeUnverified

/-!
## BFS using Mapcode (Unverified)
This section provides the Lean implementation of BFS using the `MapCodeUnverified` structure,
closely following the Python reference [19-22].
It leverages a primitive "Neighbourhood Search" (ns) as an inner Mapcode machine.
-/

-- **Mapcode for Primitive - Neighbourhood Search (ns)**
-- This part corresponds to the Python `rho_ns`, `F_ns`, `pi_ns` functions [20, 21].
abbrev NSInput := Graph × Nat × List Nat × List Nat -- (G, s_current_node, explored_global, Q_global)
abbrev NSState := Graph × Nat × List Nat × List Nat × Nat -- (G, s_current_node, explored_global, Q_global, i_neighbor_index)
abbrev NSOutput := Graph × List Nat × List Nat -- (G_unchanged, explored_updated, Q_updated)

def rho_ns : NSInput → NSState
  | (G, s, explored, Q) => (G, s, explored, Q, 0)

def F_ns : NSState → NSState
  | (G, s, explored, Q, i) =>
    let neighbors := G[s]! -- Access G[s], assumes s is a valid index in G
    if i < neighbors.length then
      let v := neighbors[i]! -- Access G[s][i], assumes i is a valid index in neighbors
      if ¬ (v ∈ explored) ∧ ¬ (v ∈ Q) then
        (G, s, explored, Q ++ [v], i + 1) -- Enqueue new neighbor
      else
        (G, s, explored, Q, i + 1) -- Move to next neighbor
    else
      -- All neighbors of 's' processed; this is a fixed point for F_ns.
      -- The state `x` is returned unchanged [21].
      (G, s, explored, Q, i)

def pi_ns : NSState → NSOutput
  | (G, _, explored, Q, _) => (G, explored, Q)

-- The `ns` primitive as an unverified Mapcode machine.
def nsMapcodeUnverified : MapCodeUnverified NSInput NSOutput NSState where
  ρ := rho_ns
  F := F_ns
  π := pi_ns

-- **Mapcode for BFS**
-- This section implements the main BFS logic using the `nsMapcodeUnverified` as a subroutine.
-- It corresponds to the Python `rho`, `F`, `pi` functions for BFS [21, 22].
abbrev BFSInput := Graph × Nat -- (G, s_start_node)
abbrev BFSState := Graph × Nat × List Nat × List Nat -- (G, s_current_node, explored_list, Q_queue)
abbrev BFSOutput := List Nat -- explored_list

def rho_bfs : BFSInput → BFSState
  | (G, s_start) => (G, s_start, [], [s_start]) -- Initialize explored as empty, Q with start node [21]

def F_bfs : BFSState → BFSState
  | (G, s, explored, Q) =>
    if Q.isEmpty then -- If queue is empty, BFS is complete, state is a fixed point [21]
      (G, s, explored, Q)
    else
      let s2 := Q.head! -- Get the first element from the queue (Q)
      let Q2 := Q.tail! -- Get the rest of the queue (Q[1:])
      let explored2 := explored ++ [s2] -- Add s2 to the list of explored nodes

      -- Call the `ns` primitive to explore neighbors of `s2` [22].
      -- `nsMapcodeUnverified.run` internally handles the iteration for `F_ns` until fixed point.
      let (G_new, explored3, Q3) := nsMapcodeUnverified.run (G, s2, explored2, Q2)
      (G_new, s2, explored3, Q3) -- Return updated state

def pi_bfs : BFSState → BFSOutput
  | (_, _, explored, _) => explored -- The final output is the list of explored nodes [22]

-- The main BFS unverified Mapcode machine.
def bfsMapcodeUnverified : MapCodeUnverified BFSInput BFSOutput BFSState where
  ρ := rho_bfs
  F := F_bfs
  π := pi_bfs

-- Convenience function to run the unverified BFS.
def bfsUnverified (input : BFSInput) : BFSOutput :=
  bfsMapcodeUnverified.run input

-- Example usage (from Python reference code [22]):
-- bfs(({0:[2,3,1],1:[0],2:[0,4],3:[0],4:[2]},0))
def testGraph : Graph := #[ [2,3,1], [0], [0,4], [0], [2] ]
def startNode := 0

-- To run this in Lean, you would typically use `#eval`:
#eval bfsUnverified (testGraph, startNode)
-- Expected output for this graph starting from 0: [0,2,3,1,4]
-- (The precise order depends on graph representation and neighbor iteration, but these nodes should be explored).

-- Additional test to show the algorithm working
#eval bfsUnverified (testGraph, 0)  -- Starting from node 1
#eval bfsUnverified (testGraph, 2)  -- Starting from node 2

end BFSMapcodeUnverified
