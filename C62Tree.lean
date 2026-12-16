import C62Masks
namespace Erdos939.C62

inductive Tree
  | leaf (v : List Nat)
  | branch (h : Nat) (a b : Tree)

def locate (y : Nat) : Tree → Nat → Bool
  | .leaf ys, _ => ys.contains y
  | .branch h a b, i => if Nat.ble h i then locate y b (Nat.sub i h) else locate y a i

def finalCheck (x : Nat) : List Nat → Bool
  | [] => true
  | y::ys => (!(hit (Nat.add x y) && Nat.beq (Nat.gcd x y) 1)) && finalCheck x ys

def probe (x : Nat) : Tree → Nat → Bool
  | .leaf v, bits => Nat.beq bits 0 || finalCheck x v
  | .branch h a b, bits => Nat.beq bits 0 ||
     (probe x a (Nat.mod bits (Nat.shiftLeft 1 h)) && probe x b (Nat.shiftRight bits h))

def fold (j : Nat) : Nat → Nat → Nat
  | 0, v => v
  | k+1, v =>
    let u := fold j k v
    Nat.lor u (Nat.shiftRight u ((2^k)*j))

def project (k m x oddMask evenMask : Nat) :=
  fold 65521 k (Nat.land oddMask
    (Nat.shiftRight (Nat.lor evenMask (Nat.shiftLeft evenMask m)) (((x/16)+1)%m)))

structure Side where
  t : Tree
  v2 : Nat
  v3 : Nat
  v5 : Nat
  v7 : Nat
  v11 : Nat
  v13 : Nat

def sig (a : Side) (x : Nat) :=
  project 1 131042 x a.v2 c2 &&&
  project 2 196563 x a.v3 c3 &&&
  project 3 327605 x a.v5 c5 &&&
  project 3 458647 x a.v7 c7 &&&
  project 4 720731 x a.v11 c11 &&&
  project 4 851773 x a.v13 c13

def validY (a : Side) (y : Nat) : Bool :=
  a.v2.testBit (y/16%131042) &&
  a.v3.testBit (y/16%196563) &&
  a.v5.testBit (y/16%327605) &&
  a.v7.testBit (y/16%458647) &&
  a.v11.testBit (y/16%720731) &&
  a.v13.testBit (y/16%851773) &&
  locate y a.t (y/16%65521)

def rows (a : Side) : List Nat → Bool
  | [] => true
  | x::xs => probe x a.t (Nat.mod (sig a x) (Nat.shiftLeft 1 65521)) && rows a xs
end Erdos939.C62
