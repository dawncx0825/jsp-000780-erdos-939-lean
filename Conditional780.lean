import Height780
import Finite74

namespace Erdos939

/-- Full statement with compiler trust for the finite calculation.
    This file is deliberately separate from the kernel-only route. -/
theorem negativeWithCompiler : ¬ (∀ r ≥ 4, (Erdos939Sums r).Nonempty) :=
  negativeOfBounds verifiedRationalBounds Fast.verifiedWithCompiler

#print axioms negativeWithCompiler
end Erdos939
