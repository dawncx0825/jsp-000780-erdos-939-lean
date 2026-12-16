import Residues780
import Mathlib.Tactic.IntervalCases

namespace Erdos939

theorem delta780_of_square {n v : ℕ} (hn : 0 < n) (hv : v^2 = n) :
    ∃ t : ℕ, delta780 n = t^2 := by
  have he := delta780_spec n
  generalize Nat.floorRoot 4 n = w at he
  have hw : 0 < w := by
    by_contra! h
    rw [show w=0 by omega] at he
    simp at he
    omega
  have hdiv : (w^2)^2 ∣ v^2 := by
    rw [hv, ←pow_mul, he]
    exact dvd_mul_left _ _
  obtain ⟨t,ht⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hdiv
  refine ⟨t,Nat.eq_of_mul_eq_mul_right (by positivity : 0 < w^4) ?_⟩
  rw [←he,←hv,ht]
  ring

private theorem delta780_odd {n : ℕ} (ho : ¬ 2 ∣ n) : ¬2 ∣ delta780 n :=
  fun h => ho (h.trans ⟨_,delta780_spec n⟩)

theorem delta780_square_one {n u : ℕ} (ho : ¬2 ∣ n) (hu : u^2 = n)
    (height : 2^34 ≤ u) (weighted : n*delta780 n^2 < 2^74) :
    delta780 n = 1 := by
  have hlo : 2^68 ≤ n := by rw [←hu]; exact Nat.pow_le_pow_left height 2
  have hδ : delta780 n < 8 := by
    by_contra! h
    have := Nat.mul_le_mul hlo (Nat.pow_le_pow_left h 2)
    omega
  have odd := delta780_odd ho
  obtain ⟨t,ht⟩ := delta780_of_square (show 0 < n by omega) hu
  have hlt : t < 3 := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by omega)
  interval_cases t <;> omega

theorem delta780_square_gap {a b v : ℕ} (ha : 0 < a) (hb : 0 < b)
    (co : a.Coprime b) (fa : Nat.Full 4 a) (ev : 2 ∣ a)
    (bound : a+b < 2^74) (hv : v^2=b) (hc : delta780 (a+b) = 1) :
    49 ≤ delta780 b := by
  have he16 := full_even_sixteen780 ha fa ev
  have md := (deltas_congruent780 co).of_dvd (Nat.dvd_gcd he16 (by decide))
  rw [hc] at md
  have hmd : delta780 b % 16 = 1 := md
  have hne : delta780 b ≠ 1 := fun h => notBothDeltaOne780 ha hb co fa bound h hc
  obtain ⟨t,ht⟩ := delta780_of_square hb hv
  by_contra! h
  have hlt : t < 7 := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by omega)
  interval_cases t <;> omega

#print axioms delta780_square_one
#print axioms delta780_square_gap
end Erdos939
