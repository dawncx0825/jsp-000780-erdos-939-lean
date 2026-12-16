import BatchData
import L0Fetch
import L0Bits
import ab.Diff780

namespace Erdos939.Folded
open Erdos939.Diff Erdos939.Large0
inductive Tree
  | leaf (ys : List Nat)
  | node (width : Nat) (l r : Tree)

def locate (y : Nat) : Tree → Nat → Bool
  | .leaf ys, _ => ys.contains y
  | .node w l r, i => if Nat.blt i w then locate y l i else locate y r (Nat.sub i w)

def reflect (rev : Bool) (v : Nat) := if rev then Nat.sub 18889465931478580854784 v else v
def filterPair (x y : Nat) : Bool :=
  !(Nat.blt x y && Nat.beq (Nat.mod (Nat.sub y x) 16) 0 &&
    Nat.beq (Nat.gcd x y) 1 && Batch.possible (Nat.sub y x))

def probe (rev : Bool) (a : Nat) : Tree → Nat → Bool
  | .leaf ys, bits => Nat.beq bits 0 ||
      ys.all fun b => if rev then filterPair b a else filterPair a b
  | .node w l r, bits => Nat.beq bits 0 ||
      (probe rev a l (Nat.land bits (Nat.sub (Nat.shiftLeft 1 w) 1)) &&
       probe rev a r (Nat.shiftRight bits w))

def maskTest (q : Nat) (m : Mask) := fetch m.columns (Nat.mod q m.width)

def column (rev : Bool) (tree : Tree) (ms : List Mask) (b : Nat) :=
  let q := Nat.shiftRight (reflect rev b) 4
  ms.all (maskTest q) && locate b tree (Nat.mod q j)

def row (rev : Bool) (tree : Tree) (ms : List Mask) (a : Nat) :=
  probe rev a tree (sig j (reflect rev a) ms)
end Erdos939.Folded
