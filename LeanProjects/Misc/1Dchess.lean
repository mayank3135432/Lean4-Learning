import Mathlib



@[grind]
def Finset.argmin [DecidableEq α] [LinearOrder α]
  (s : Finset α) (hne : s.Nonempty) (f : α → ℕ) : α := by
  have list_ne : (s.sort (fun a b => a ≤ b)) ≠ [] := by
    rw [←Finset.sort_empty (fun a b => a ≤ b)]
    apply Finset.Nonempty.ne_empty at hne
    by_contra nn
    simp only [Finset.sort_empty] at nn
    have : (s.sort (fun a b => a ≤ b)).toFinset =
    ((∅ : Finset α).sort (fun a b => a ≤ b)).toFinset := by
      simp [nn]
    rw [s.sort_toFinset (fun a b => a ≤ b)] at this
    rw [(∅ : Finset α).sort_toFinset (fun a b => a ≤ b)] at this
    exact hne this
  have : List.argmin f (s.sort (fun a b => a ≤ b)) ≠ none := by
    by_contra nn
    rw [List.argmin_eq_none] at nn
    exact list_ne nn
  exact Option.get (List.argmin f ((s.sort (fun a b => a ≤ b)))) (Option.ne_none_iff_isSome.mp this)

#check List.le_of_mem_argmin
#check List.not_lt_of_mem_argmin
#check not_lt

@[grind ., grind =>]
theorem Finset.hargmin [DecidableEq α] [LinearOrder α]
  (s : Finset α) (hne : s.Nonempty) (f : α → ℕ) :
  ∀ xn ∈ s, f (Finset.argmin s hne f) ≤ f xn:= by
  intro x hx
  unfold Finset.argmin
  simp only
  rw [←Finset.mem_sort (fun a b => a ≤ b)] at hx
  rw [←not_lt]
  apply List.not_lt_of_mem_argmin hx
  aesop -- how does this even work ??? Feels like magic .


#check List.argmin_mem
@[grind ., grind =>]
theorem Finset.h2argmin [DecidableEq α] [LinearOrder α]
  (s : Finset α) (hne : s.Nonempty) (f : α → ℕ) :
  (Finset.argmin s hne f) ∈ s:= by
  unfold Finset.argmin
  simp only
  rw [←Finset.mem_sort (fun a b => a ≤ b)]
  apply List.argmin_mem (β := ℕ) (f := f)
  aesop


@[grind]
inductive Square
| A | B | C | D | E | F | G | H
deriving Repr, DecidableEq


@[grind]
def Square.toNat : Square → Nat
  | .A => 0
  | .B => 1
  | .C => 2
  | .D => 3
  | .E => 4
  | .F => 5
  | .G => 6
  | .H => 7
def Nat.toSquare (n : Nat) (hn : n ≤ 7) : Square :=
  match n with
  | 0 => .A
  | 1 => .B
  | 2 => .C
  | 3 => .D
  | 4 => .E
  | 5 => .F
  | 6 => .G
  | 7 => .H

@[grind, grind ., grind →, simp, grind =]
instance : LT Square where
  lt a b := a.toNat < b.toNat

@[grind, grind ., grind →, simp, grind =] -- idk removing any of these will cause
-- inferInstance tactic in the proof of LinearOrder Square instacne .toDecideableLE
-- to CHANGE. AAHHHH.
instance : LE Square where
  le a b := a.toNat ≤ b.toNat

#eval Square.A = Square.B
#eval Square.A < Square.B
#eval Square.A ≤ Square.B


@[grind, grind ., grind →, simp]
instance : LinearOrder Square where
  le := (· ≤ ·)
  lt := (· < ·)
  le_refl := by grind [LE.le]
  le_trans := by grind [LE.le]
  le_antisymm := by grind [LE.le]
  le_total := by grind [LE.le]
  toDecidableLE := by
    unfold DecidableLE
    unfold DecidableRel
    intro a b
    unfold LE.le
    dsimp
    apply inferInstance
  lt_iff_le_not_ge := by
    grind [LT.lt, LE.le]  -- BAH, Why cannot grind do these by defalult smh .


@[grind]
def Square.Next : Square → Option Square :=
  fun x =>
    match x with
    | Square.A => some Square.B
    | Square.B => some Square.C
    | Square.C => some Square.D
    | Square.D => some Square.E
    | Square.E => some Square.F
    | Square.F => some Square.G
    | Square.G => some Square.H
    | Square.H => none

#eval (Square.Next Square.A).get (by grind)

@[grind]
def Square.Prev : Square → Option Square :=
  fun x =>
    match x with
    | Square.A => none
    | Square.B => some Square.A
    | Square.C => some Square.B
    | Square.D => some Square.C
    | Square.E => some Square.D
    | Square.F => some Square.E
    | Square.G => some Square.F
    | Square.H => some Square.G

@[grind ., simp]
theorem itis : ∀ q : Square, q ≤ Square.H := by
  intro q
  cases q <;> grind [LT.lt, LE.le]

/-
def helper {α : Type} (a : α) (s : Finset α) (h : a ∈ s) : {x : α // x ∈ s} := ⟨a, h⟩

instance {α : Type} {s : Finset α} : DecidableEq {a : α // a ∈ s} := by
  unfold DecidableEq
  intro a b
  let := Decidable (a.val = b.val)


def helper2 {α : Type} (s : Finset α) : Finset {a : α // a ∈ s} := by

  --s.image helper
  sorry

 -/-- difference between Square.dist and Square_dist
@[grind, grind ., simp]
def Square.dist (x y : Square) : ℕ := Nat.dist y.toNat x.toNat
@[grind, grind ., simp]
def Square.dist_between (x y : Square) (_ : x < y) : Finset ℕ :=
  Finset.Icc (x.toNat + 1) (y.toNat - 1)
#check Finset.attach
@[grind, grind ., simp]
def Square.Ball (centre : Square) (radius : ℕ) : Finset Square:=
  let lb := if centre.toNat - radius < 0 then 0 else centre.toNat - radius
  let ub := if 7 < centre.toNat + radius then 7 else centre.toNat + radius
  let finalset := (Finset.Icc lb ub)
  /- let foo := (fun n : Nat => fun h : n ∈ finalset => n.toSquare (by
    unfold finalset at h
    unfold lb at h
    unfold ub at h
    grind
  )) -/
  let foo := (fun n : {n // n ∈ finalset} => n.val.toSquare (by
    unfold finalset at n
    unfold ub at n
    unfold lb at n
    grind
  ))
  finalset.attach.image foo

@[grind, grind ., simp]
def Square.HollowBall (centre : Square) (radius : ℕ) : Finset Square:=
  let lb := if centre.toNat - radius < 0 then 0 else centre.toNat - radius
  let ub := if 7 < centre.toNat + radius then 7 else centre.toNat + radius
  let finalset : Finset ℕ := {lb, ub}
  let foo := (fun n : {n : ℕ // n ∈ finalset} => n.val.toSquare (by
    unfold finalset at n
    unfold ub at n
    unfold lb at n
    grind
  ))
  finalset.attach.image foo

#eval Finset.Icc 0 3
#eval Finset.Icc 3 0
#eval Square.E.Ball 2
#eval Square.E.HollowBall 2
/-
def Square.dist (x y : Square) :=
  if h : x < y then 1 + Square.dist (x.Next.get (by
    have : x ≠ Square.H := by grind [LT.lt, LE.le]
    unfold Square.Next
    grind)) y
  else if ho : y < x then 1 + Square.dist (y.Next.get (by
    have : y ≠ Square.H := by grind [LT.lt, LE.le]
    unfold Square.Next
    grind)) x
  else 0 -/

inductive Color
| white
| black
deriving Repr, DecidableEq
#eval Color.white = Color.white

inductive PieceType
| king
| knight
| rook
deriving Repr, DecidableEq

structure Piece where
  color : Color
  kind : PieceType
deriving Repr, DecidableEq

def Board := Square → Option Piece

def emptyBoard : Board :=
  fun _ => none

structure Position where
  board : Board
  turn : Color
  halfMoveClock : Nat
  fullMove : Nat

structure Move where
  From : Square
  To   : Square


def legalKingMoves :
  Position →
  Square →
  Finset Square := by
    intro Pos Sq
    let fil := fun x : Square =>
      if h : (Pos.board x).isSome then ((Pos.board x).get h).color ≠ Pos.turn else True
    exact (Sq.HollowBall 1).filter fil


#check Finset.filter
def legalKnightMoves :
  Position →
  Square →
  Finset Square := by
  intro Pos Sq
  let fil := fun x : Square =>
    if h : (Pos.board x).isSome then ((Pos.board x).get h).color ≠ Pos.turn else True
  let fi := (Sq.HollowBall 2).filter fil
  -- what if I put n existential conditon here in if ? Will it compute ? -- Decidable issue
  exact fi

def legalRookMoves :
  Position →
  Square →
  Finset Square := by
    intro Pos Sq
    let initset := Sq.Ball 7

    sorry


def Square.filterRight (Sq : Square) (Fset : Finset Square) (hFset : Sq ∈ Fset) (Pos : Position) : Finset Square :=
  let getYourColorSqs := fun x : Square =>
    if h : (Pos.board x).isSome then ((Pos.board x).get h).color = Pos.turn else False
  let getOppColorSqs := fun x : Square =>
    if h : (Pos.board x).isSome then ((Pos.board x).get h).color ≠ Pos.turn else False
  let getOccupuedSqs := fun x : Square =>
    (Pos.board x).isSome = True
  let RightSet := Fset.filter (fun x => Sq ≤ x)
  -- BIG WHOOPSIE. BIG BAD BAD MISTAKE. Exlculde Sq and Exclude epty sqyarea
  let nearestColPieceSq : Square := (RightSet).argmin (by
    have : Sq ∈ RightSet := by -- I had to point out this lemma.
    -- Why can't grind do so by itself ? SMH
      unfold RightSet
      grind
    grind
    ) (fun x => Sq.dist x)
  -- if nearestColPieceSq is same color, filter in every x < nearestColPieceSq else
  -- filter in every x ≤ nearestColPieceSq
  if ((Pos.board nearestColPieceSq).get (by
    unfold nearestColPieceSq
    --unfold RightSet
    have := RightSet.h2argmin (by grind) (fun x => Sq.dist x)


    sorry

    )).color = Pos.turn then
    RightSet.filter (fun x => x < nearestColPieceSq)
  else
    RightSet.filter (fun x => x ≤ nearestColPieceSq)
