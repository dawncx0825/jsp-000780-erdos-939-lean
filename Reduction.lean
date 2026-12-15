import Erdos939PowerfulSums.Binomial
import Mathlib.Tactic

namespace Erdos939
-- Cambie's example. Adapted from FormalConjectures 939 (Apache 2.0).
theorem five : (Erdos939Sums 5).Nonempty := by
  unfold Erdos939Sums
  simp [Set.Nonempty]
  use {2^8 * 3^10 * 5^7, 2^12 * 23^6, 11^5 * 13^5}
  simp
  constructor
  · unfold Finset.Coprime
    aesop
  · norm_num [Nat.Full, Nat.primeFactors, Nat.primeFactorsList]

theorem reduction : (∀ r ≥ 4, (Erdos939Sums r).Nonempty) ↔ (Erdos939Sums 4).Nonempty := by
  constructor
  · exact fun h => h 4 le_rfl
  intro h r hr
  rcases show r = 4 ∨ r = 5 ∨ 6 ≤ r by omega with rfl | rfl | h6
  · exact h
  · exact five
  · exact (abundantSums r h6).nonempty

#print axioms five
#print axioms abundantSums
#print axioms reduction

def Triple : Prop :=
  ∃ a b : ℕ, 0 < a ∧ a < b ∧ Nat.Coprime a b ∧
    (4).Full a ∧ (4).Full b ∧ (4).Full (a+b)

theorem pair : (Erdos939Sums 4).Nonempty ↔ Triple := by
  constructor
  · rintro ⟨s,hcard,hg,hs,hf⟩
    obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hcard
    have ha := hf a (by simp)
    have hb := hf b (by simp)
    simp only [Finset.sum_pair hab] at hs
    have cop : Nat.Coprime a b := by
      simp [Finset.Coprime] at hg
      exact Nat.coprime_iff_gcd_eq_one.mpr hg
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a,b,ha.1,h,cop,ha.2,hb.2,hs⟩
    · exact ⟨b,a,hb.1,h,cop.symm,hb.2,ha.2,add_comm a b ▸ hs⟩
  · rintro ⟨a,b,ha,h,cop,fa,fb,fs⟩
    refine ⟨{a,b}, ?_, coprimeFinset (by simp : a ∈ ({a,b} : Finset ℕ)) (by simp : b ∈ ({a,b} : Finset ℕ)) cop, ?_, ?_⟩
    · simp [h.ne]
    · simpa [h.ne] using fs
    · intro s hmem
      simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact ⟨ha,fa⟩
      · exact ⟨lt_trans ha h,fb⟩

theorem main_iff_triple : (∀ r ≥ 4, (Erdos939Sums r).Nonempty) ↔ Triple :=
  reduction.trans pair

#print axioms main_iff_triple

end Erdos939
