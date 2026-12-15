import OAI.NumberTheory.Beal.SpectralBound.Inequality
import OAI.NumberTheory.Beal.Cyclic.LocalEstimate
import OAI.NumberTheory.Beal.Cyclic.Bridge
import OAI.NumberTheory.Beal.Cyclic.Rational

-- Specialize the first two steps of OpenAI/math's Beal.Main.conjecture.
namespace Erdos939
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

theorem verifiedRationalBounds : RationalBounds :=
  rationalBounds (global_of_spectral @Spectral.inequality localBridge)

theorem height780 {T U V : ℕ} (h : PrimitiveSum T U V)
    (fT : Full 4 T) (fU : Full 4 U) (fV : Full 4 V) :
    max T (max U V) < 2^74 :=
  verifiedRationalBounds.c4_lt h fT fU fV

#print axioms verifiedRationalBounds
#print axioms height780
end Erdos939
