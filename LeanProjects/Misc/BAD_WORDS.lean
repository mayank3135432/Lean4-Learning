--import Mathlib
@[grind, simp]
def bleep (word : String) : String :=
  String.ofList (List.replicate word.length '*')

@[grind, simp]

def filterBadWords (badWords : List String) (text : String) : String :=
  let words := text.splitOn " "
  let filtered :=
    words.map fun w =>
      if badWords.contains w.toLower then
        bleep w
      else
        w
  String.intercalate " " filtered


#eval filterBadWords ["fuck", "shit", "ass", "bitch", "damn", "hell", "crap", "n*gga"] "This is a whole ass string with some fuck shit bad words in it, you n*gga !"

/-
theorem hfilterBadWord (badWords : List String) (text : String) : ∀ curse ∈ badWords, curse ∉ (filterBadWords badWords text).splitOn " " := by
  intro curse hcurse
  by_contra
  unfold filterBadWords at this
  simp at this
  sorry
 -/
-- Example usage:
def main : IO Unit := do
  let badWords : List String := ["fuck", "shit", "ass", "bitch", "damn", "hell", "crap", "n*gga"]

  let input := "This is a whole ass string with some fuck shit bad words in it, you n*gga !"

  let result := filterBadWords badWords input
  IO.println result
