import Init
namespace Erdos939.Cover

/-- Exactly n nonnegative integers in little-endian base 2^74. -/
def unpack74 : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, bits => Nat.mod bits 18889465931478580854784 :: unpack74 n (Nat.shiftRight bits 74)

end Erdos939.Cover
