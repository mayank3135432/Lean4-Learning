import Mathlib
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

def NoBleepInBadWords (badWords : List String) : Prop :=
  ∀ w : String, badWords.contains (bleep w).toLower = false

theorem filtered_words_clean
    (badWords : List String) (words : List String)
    (h_no_bleep : NoBleepInBadWords badWords) :
    ∀ w' ∈ words.map (fun w => if badWords.contains w.toLower then bleep w else w),
      badWords.contains w'.toLower = false := by
  intro w' hw'
  -- Unpack w' as coming from some original word w in words
  rcases List.mem_map.mp hw' with ⟨w, _, rfl⟩
  -- Case split on whether w was a bad word or not
  split_ifs with h
  · -- Case 1: w was a bad word (badWords.contains w.toLower = true)
    -- It was replaced by `bleep w`, which is clean by assumption h_no_bleep
    exact h_no_bleep w
  · -- Case 2: w was clean (badWords.contains w.toLower = false)
    -- It remained unchanged as `w`, so badWords.contains w.toLower is false (h)
    -- `split_ifs` hands us `¬(… = true)`; convert it to `… = false`.
    exact Bool.eq_false_iff.mpr h


/-- The list of (possibly bleeped) words that `filterBadWords` joins back together. -/
def filteredWords (badWords : List String) (text : String) : List String :=
  (text.splitOn " ").map fun w =>
    if badWords.contains w.toLower then bleep w else w

/-- `filterBadWords` is exactly `filteredWords` re-joined by spaces.
Provable by `rfl`: the kernel zeta-reduces the `let`s in `filterBadWords`'s body. -/
theorem filterBadWords_eq_intercalate (badWords : List String) (text : String) :
    filterBadWords badWords text = String.intercalate " " (filteredWords badWords text) :=
  rfl

/-- Assuming `intercalate`/`splitOn` round-trips on the filtered word list
(true here, since neither a word from `splitOn " "` nor a `bleep`ed word contains
a space, and `text.splitOn " "` is never the empty list), no bad word survives. -/
theorem filterBadWords_correct
    (badWords : List String) (text : String)
    (h_no_bleep : NoBleepInBadWords badWords)
    (h_split : (String.intercalate " " (filteredWords badWords text)).splitOn " "
                 = filteredWords badWords text) :
    ∀ w' ∈ (filterBadWords badWords text).splitOn " ",
      badWords.contains w'.toLower = false := by
  intro w' hw'
  rw [filterBadWords_eq_intercalate, h_split] at hw'
  exact filtered_words_clean badWords (text.splitOn " ") h_no_bleep w' hw'


-- Example usage:
def main : IO Unit := do
  let badWords : List String := ["fuck", "shit", "ass", "bitch", "damn", "hell", "crap", "n*gga"]

  let input := "This is a whole ass string with some fuck shit bad words in it, you n*gga !"

  let result := filterBadWords badWords input
  IO.println result
