inductive PropForm where
  | var   : String → PropForm
  | truth : PropForm
  | falsity : PropForm
  | not   : PropForm → PropForm
  | and   : PropForm → PropForm → PropForm
  | or    : PropForm → PropForm → PropForm
  | imp   : PropForm → PropForm → PropForm
deriving Repr, DecidableEq

def ex1 : PropForm :=
  PropForm.imp
    (PropForm.var "P")
    (PropForm.not (PropForm.var "Q"))

--`#eval sizeOf ex1
