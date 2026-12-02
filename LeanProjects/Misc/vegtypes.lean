inductive Vegetable
  | Lettuce
  | Onion
  | Carrot
  | Cabbage
  | Pepper
  | Toamto



--def VeggieEq : Type := (List Vegetable) × Int

inductive Properties
  | VeggieEq (Veggies : List Vegetable) (n : Int)
  | NumVeg (Props : List (Int × Vegetable))
  | EOtotal (EvenTotal : Int) (OddTotal : Int)
  | Fewest (Veggie : Vegetable) (n : Int)
  | Most (Veggie : Vegetable) (n : Int)
  | CompleteSet (n : Int)
  | FewestTotalVeggies (n : Int)
  | MostTotalVeggies (n : Int)
  | MissingVeggieType (n : Int)
  | VeggieTypeAtleast (min : Int) (n : Int)


structure Card where
  veggieside : Vegetable
  pointside : Properties

def Game := List Card

-- 18 cards per player
