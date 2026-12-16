import Fast
import SquareCheck780

namespace SqLite
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem odd_eq : ts = Erdos939.SquarePair.odds := beq_iff_eq.mp (by decide +kernel)
theorem even_eq : es = Erdos939.SquarePair.evens := beq_iff_eq.mp (by decide +kernel)


#print axioms odd_eq
#print axioms even_eq
end SqLite
