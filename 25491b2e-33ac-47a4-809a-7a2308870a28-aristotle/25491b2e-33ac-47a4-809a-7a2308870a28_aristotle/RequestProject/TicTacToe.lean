import Mathlib

/-!
# Tic-Tac-Toe Formalization

A minimal but correct formalization of Tic-Tac-Toe in Lean 4.
-/

-- ============================================================================
-- Player
-- ============================================================================

/-- The two players. -/
inductive Player
  | X
  | O
  deriving DecidableEq, Repr

/-- The opponent of a player. -/
def Player.other : Player → Player
  | X => O
  | O => X

@[simp] lemma Player.other_other (p : Player) : p.other.other = p := by cases p <;> rfl

-- ============================================================================
-- Board
-- ============================================================================

/-- A position on the 3×3 board. -/
abbrev Pos := Fin 3 × Fin 3

/-- A board is a partial function from positions to players.
    `none` means the cell is empty. -/
def Board := Pos → Option Player

instance : Repr Board where
  reprPrec b _ :=
    let row (r : Fin 3) : String :=
      String.intercalate " | " <| (List.finRange 3).map fun c =>
        match b (r, c) with
        | some Player.X => "X"
        | some Player.O => "O"
        | none          => "."
    String.intercalate "\n" <| (List.finRange 3).map row

/-- The empty board. -/
def Board.empty : Board := fun _ => none

/-- Whether a position is unoccupied. -/
def Board.free (b : Board) (pos : Pos) : Prop := b pos = none

instance (b : Board) (pos : Pos) : Decidable (b.free pos) :=
  inferInstanceAs (Decidable (b pos = none))

-- ============================================================================
-- Placing a move
-- ============================================================================

/-- Place `p` at `pos` on the board. Overwrites any existing mark. -/
def Board.place (b : Board) (p : Player) (pos : Pos) : Board :=
  Function.update b pos (some p)

/-- A valid (legal) move only places on a free cell. -/
def Board.validMove (b : Board) (p : Player) (pos : Pos) (b' : Board) : Prop :=
  b.free pos ∧ b' = b.place p pos

-- ============================================================================
-- Winning positions
-- ============================================================================

/-- The eight winning lines: 3 rows, 3 columns, 2 diagonals. -/
def winLines : List (List Pos) :=
  -- rows
  [ [(0,0),(0,1),(0,2)],
    [(1,0),(1,1),(1,2)],
    [(2,0),(2,1),(2,2)],
  -- columns
    [(0,0),(1,0),(2,0)],
    [(0,1),(1,1),(2,1)],
    [(0,2),(1,2),(2,2)],
  -- diagonals
    [(0,0),(1,1),(2,2)],
    [(0,2),(1,1),(2,0)] ]

/-- Player `p` wins on board `b` if some winning line is entirely filled by `p`. -/
def Board.wins (b : Board) (p : Player) : Prop :=
  ∃ line ∈ winLines, ∀ pos ∈ line, b pos = some p

instance (b : Board) (p : Player) : Decidable (b.wins p) := by
  unfold Board.wins winLines
  exact inferInstance

-- ============================================================================
-- Game-over predicate
-- ============================================================================

/-- The board is full (no free cell). -/
def Board.full (b : Board) : Prop :=
  ∀ pos : Pos, ¬b.free pos

instance (b : Board) : Decidable (Board.full b) := by
  unfold Board.full Board.free
  exact Fintype.decidableForallFintype

/-- The game is over when someone has won or the board is full. -/
def Board.gameOver (b : Board) : Prop :=
  b.wins Player.X ∨ b.wins Player.O ∨ Board.full b

instance (b : Board) : Decidable (Board.gameOver b) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

-- ============================================================================
-- Basic properties
-- ============================================================================

/-- Placing a mark on an empty board is always valid. -/
theorem Board.empty_validMove (p : Player) (pos : Pos) :
    Board.empty.validMove p pos (Board.empty.place p pos) :=
  ⟨rfl, rfl⟩

/-- The empty board is not game-over. -/
theorem Board.empty_not_gameOver : ¬Board.gameOver Board.empty := by decide

/-- Both players cannot simultaneously win on the same board (from a valid game).
    We state a weaker, easily provable version: if every cell is owned by X,
    then O does not win. -/
theorem Board.allX_O_not_wins :
    ¬Board.wins (fun _ => some Player.X) Player.O := by decide

-- ============================================================================
-- Demo: a concrete game
-- ============================================================================

/-- X plays center, then O plays corner, then X completes a column to win. -/
example : let b₁ := Board.empty.place .X (1,1)
          let b₂ := b₁.place .O (0,0)
          let b₃ := b₂.place .X (0,1)
          let b₄ := b₃.place .O (2,2)
          let b₅ := b₄.place .X (2,1)  -- X has column 1: (0,1),(1,1),(2,1)
          b₅.wins Player.X := by decide
