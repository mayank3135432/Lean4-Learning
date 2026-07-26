import Lean

inductive Form : Type
  | var   : Nat → Form
  | true  : Form
  | false : Form
  | not   : Form → Form
  | and   : Form → Form → Form
  | or    : Form → Form → Form
  | imp   : Form → Form → Form
deriving Repr

def interp (env : List Prop) : Form → Prop
  | .var i     => env.getD i False   -- default to False if out of bounds
  | .true      => True
  | .false     => False
  | .not f     => ¬ interp env f
  | .and f g   => interp env f ∧ interp env g
  | .or  f g   => interp env f ∨ interp env g
  | .imp f g   => interp env f → interp env g

def eval (env : List Bool) : Form → Bool
  | .var i     => env.getD i false
  | .true      => true
  | .false     => false
  | .not f     => ! eval env f
  | .and f g   => eval env f && eval env g
  | .or  f g   => eval env f || eval env g
  | .imp f g   => !eval env f || eval env g



--def vars (f : Form) : List Nat :=
  -- collect unique variable indices (implementation omitted)
/-
def tautology (f : Form) : Bool :=
  let vs := vars f
  let n := vs.length
  List.all (List.replicate n [true, false]?) -- product of Bool lists
    (fun env => eval (List.map (fun v => env.getD v false) vs) f)
-/
