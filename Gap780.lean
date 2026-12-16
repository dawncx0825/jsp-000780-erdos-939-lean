import Pure780
import Mathlib.Data.Nat.ModEq

namespace Erdos939

private theorem pow240 (x : ℕ) : x^8 ≡ x^4 [MOD 240] := by
  have h : ∀ y : Fin 240, y.val^8 % 240 = y.val^4 % 240 := by decide +kernel
  have hx : x ≡ x%240 [MOD 240] := by simp [Nat.ModEq]
  exact (hx.pow 8).trans ((show (x%240)^8 ≡ (x%240)^4 [MOD 240] from
    h ⟨x%240,Nat.mod_lt _ (by decide)⟩).trans (hx.pow 4).symm)

/-- When n is a unit modulo a divisor of 240, its fourth-power-free part
has the same residue. -/
theorem delta780_mod {n d : ℕ} (hd : d ∣ 240) (co : d.Coprime n) :
    n ≡ delta780 n [MOD d] := by
  generalize hk : delta780 n = k
  have he := delta780_spec n
  rw [hk] at he
  generalize Nat.floorRoot 4 n = x at he
  apply Nat.ModEq.cancel_left_of_coprime co.gcd_eq_one
  rw [he, show k*x^4*(k*x^4) = k^2*x^8 by ring,
    show k*x^4*k=k^2*x^4 by ring]
  exact ((pow240 x).mul_left (k^2)).of_dvd hd

theorem deltas_congruent780 {a b : ℕ} (co : a.Coprime b) :
    delta780 b ≡ delta780 (a+b) [MOD a.gcd 240] := by
  have hd := Nat.gcd_dvd_right a 240
  have h := Nat.gcd_dvd_left a 240
  have hb := delta780_mod hd (Nat.Coprime.of_dvd_left h co)
  have hc := delta780_mod hd (Nat.Coprime.of_dvd_left h (Nat.coprime_self_add_right.mpr co))
  have he : a+b ≡ b [MOD a.gcd 240] := by
    simp [Nat.ModEq,Nat.add_mod,Nat.mod_eq_zero_of_dvd h]
  exact hb.symm.trans (he.symm.trans hc)

/-- A nontrivial gap between the two fourth-power-free parts. -/
theorem delta_gap780 {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (co : a.Coprime b) (fa : Nat.Full 4 a) (bound : a+b < 2^74) :
    a.gcd 240 + 1 ≤ max (delta780 b) (delta780 (a+b)) := by
  have h := deltas_congruent780 co
  have hbp := delta780_pos hb
  have hcp := delta780_pos (show 0 < a+b by omega)
  by_contra! hsmall
  have he := h.eq_of_abs_lt (by rw [abs_lt]; omega)
  have hb' : delta780 b ∣ b := ⟨_,delta780_spec b⟩
  have hc' : delta780 (a+b) ∣ a+b := ⟨_,delta780_spec (a+b)⟩
  rw [←he] at hc'
  have hone := Nat.eq_one_of_dvd_coprimes (Nat.coprime_add_self_right.mpr co.symm) hb' hc'
  exact notBothDeltaOne780 ha hb co fa bound hone (he ▸ hone)

theorem weighted_gap780 {a b M : ℕ} (ha : 0 < a) (hb : 0 < b)
    (co : a.Coprime b) (fa : Nat.Full 4 a) (bound : a+b < 2^74)
    (wb : b * delta780 b ^ 2 < M) (wc : (a+b) * delta780 (a+b) ^ 2 < M) :
    b * (a.gcd 240 + 1)^2 < M := by
  have h := delta_gap780 ha hb co fa bound
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left b (Nat.pow_le_pow_left h 2)) ?_
  rcases le_total (delta780 b) (delta780 (a+b)) with hle|hle
  · rw [max_eq_right hle]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) wc
  · rwa [max_eq_left hle]

#print axioms weighted_gap780
end Erdos939
