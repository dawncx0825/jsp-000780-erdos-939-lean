import L0E5
import L0E7
import L0E11
import L0E13
import L0E17
import L0E19
import L0E23
import L0E29
import L0E31
import L0E37
import L0E41
import L0E43
namespace Erdos939.Large0
def j : Nat := 370759
def goodE (d : Nat) : Bool :=
  e5.testBit (d % 1853795) &&
  e7.testBit (d % 2595313) &&
  e11.testBit (d % 4078349) &&
  e13.testBit (d % 4819867) &&
  e17.testBit (d % 6302903) &&
  e19.testBit (d % 7044421) &&
  e23.testBit (d % 8527457) &&
  e29.testBit (d % 10752011) &&
  e31.testBit (d % 11493529) &&
  e37.testBit (d % 13718083) &&
  e41.testBit (d % 15201119) &&
  e43.testBit (d % 15942637)
end Erdos939.Large0
