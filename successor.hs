module Successor where

import qualified Prelude

data Nat =
   O
 | S Nat

type Sig a = a
  -- singleton inductive, whose constructor was exist
  
successor_spec :: Nat -> Nat
successor_spec n =
  S n

