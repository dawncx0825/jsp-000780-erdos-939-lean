import Reduction
import OAI.NumberTheory.Beal.Cyclic.RationalBounds

/- Interface test for OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
   Both inputs (the analytic estimates and the finite exclusion) remain explicit. -/
namespace Erdos939
open OAI.NumberTheory.Beal

theorem toValuation {a : ℕ} (ha : 0 < a) (h : Nat.Full 4 a) :
    OAI.NumberTheory.Beal.Full 4 a := by
  intro p hp hd
  exact (hp.pow_dvd_iff_le_factorization ha.ne').mp
    (h p (Nat.mem_primeFactors.mpr ⟨hp, hd, ha.ne'⟩))

def ExcludeBelow (N : ℕ) : Prop :=
  ∀ a b : ℕ, 0 < a → a < b → Nat.Coprime a b →
    Nat.Full 4 a → Nat.Full 4 b → Nat.Full 4 (a+b) → a+b < N → False

theorem noTripleOfBounds (rb : OAI.NumberTheory.Beal.Cyclic.RationalBounds)
    (cert : ExcludeBelow (2^74)) : ¬ Triple := by
  rintro ⟨a,b,ha,hab,h,fa,fb,fc⟩
  have hb := ha.trans hab
  have hc : 0 < a+b := by omega
  have p : PrimitiveSum a b (a+b) :=
    ⟨ha, hb, hc, h, Nat.coprime_add_self_right.mpr h.symm,
      Nat.coprime_self_add_right.mpr h, .inr (.inr rfl)⟩
  have hmax := rb.c4_lt p (toValuation ha fa) (toValuation hb fb) (toValuation hc fc)
  exact cert a b ha hab h fa fb fc (max_lt_iff.mp (max_lt_iff.mp hmax).2).2

theorem negativeOfBounds (rb : OAI.NumberTheory.Beal.Cyclic.RationalBounds)
    (cert : ExcludeBelow (2^74)) : ¬ (∀ r ≥ 4, (Erdos939Sums r).Nonempty) :=
  fun hh => noTripleOfBounds rb cert (main_iff_triple.mp hh)

#print axioms toValuation
#print axioms noTripleOfBounds
#print axioms negativeOfBounds
end Erdos939
