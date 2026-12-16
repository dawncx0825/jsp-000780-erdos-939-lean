import ab.FastCheck780
namespace Erdos939.Pack15
/-- Decode low digits first. Digits are only a representation. The coverage
proof checks equality of the decoded numbers against filtered source rows. -/
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => Nat.mod v 147573952589676412928 :: unpack k (Nat.shiftRight v 67)

def pair (x y : Nat) :=
  !(Nat.blt (Nat.add x x) y && Nat.beq (Nat.gcd x y) 1 && Strip.possible (Nat.sub y x))
def safe (xs ys : List Nat) := ys.all fun y => xs.all fun x => pair x y
end Erdos939.Pack15
