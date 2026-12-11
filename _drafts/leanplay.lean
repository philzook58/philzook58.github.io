import Std
open Std
#eval ({1,2,3} : HashSet Nat)
#eval show HashMap _ _ from {(1,"fre"), (2, "bar")}

/-
#eval do
  for i : Nat in {1,2,3} do
    assert
    println! i
-/
#eval do
  for i in ({1, 2, 3} : HashSet Nat) do
    assert! i >= 0
    IO.println i

#eval do
  for i in ({1, 2, 3} : HashSet Nat) do
    println! "{i}"

#eval ({1, 2, 3} : HashSet Nat).all (· >= 0)
-- #eval {1, 2, 3} |> (HashSet.all · (· >= (0 : Nat)))
--#eval {1 : Nat, 2, 3} |> HashSet.all (· >= 0)

structure FinMap where
  ctx : Nat
  ts  : List Nat
  -- ts : List (Fin ctx)
deriving Repr, BEq, Hashable

#eval FinMap.mk 3 [0,0,0]
#eval show FinMap from {ctx := 3, ts := [0,0,0]}

structure FinMap2 where
  ctx : Nat
  --ts  : List Nat
  ts : List (Fin ctx)
deriving Repr, BEq, Hashable

#eval FinMap2.mk 3 [0,1,5] -- interesting it auto mods.
