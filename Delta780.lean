import Generate780
import Mathlib.Data.Nat.Factorization.Root
import Mathlib.Tactic.Ring

namespace Erdos939

/-- The fourth-power-free part, with prime exponents reduced modulo 4. -/
def delta780 (n : ℕ) := n / (Nat.floorRoot 4 n)^4

theorem delta780_spec (n : ℕ) : n = delta780 n * (Nat.floorRoot 4 n)^4 :=
  (Nat.div_mul_cancel Nat.floorRoot_pow_dvd).symm

theorem delta780_pos {n : ℕ} (hn : 0 < n) : 0 < delta780 n := by
  have e := delta780_spec n
  by_contra! h
  rw [show delta780 n = 0 by omega, zero_mul] at e
  omega

theorem delta780_factorization (n p : ℕ) :
    (delta780 n).factorization p = n.factorization p % 4 := by
  rw [delta780, Nat.factorization_div Nat.floorRoot_pow_dvd, Finsupp.tsub_apply,
    Nat.factorization_pow, Nat.factorization_floorRoot, Finsupp.smul_apply,
    Finsupp.floorDiv_apply, smul_eq_mul]
  change n.factorization p - 4 * (n.factorization p / 4) = _
  omega

theorem delta780_small (n p : ℕ) (_hp : Nat.Prime p) :
    (delta780 n).factorization p ≤ 3 := by
  rw [delta780_factorization]
  omega

theorem delta780_unique {n k t : ℕ} (hn : 0 < n) (e : n = k*t^4)
    (h : ∀ p : ℕ, p.Prime → k.factorization p ≤ 3) : delta780 n = k := by
  have hk : k ≠ 0 := by intro h0; rw [h0, zero_mul] at e; omega
  have ht : t^4 ≠ 0 := by intro h0; rw [h0, mul_zero] at e; omega
  apply Nat.eq_of_factorization_eq (delta780_pos hn).ne' hk
  intro p
  by_cases hp : Nat.Prime p
  · have := h p hp
    rw [delta780_factorization,e,Nat.factorization_mul hk ht,Finsupp.add_apply,
      Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]

theorem delta780_of_split {n x y z w : ℕ} (hn : 0 < n) (hy : 0 < y) (hz : 0 < z)
    (hw : 0 < w) (hs : Squarefree (y*z*w)) (he : n = x^4 * (y^5 * (z^6 * w^7))) :
    delta780 n = y*z^2*w^3 := by
  apply delta780_unique (t := x*y*z*w) hn
  · rw [he]
    ring
  · intro p _
    have h := hs.natFactorization_le_one p
    rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      Finsupp.add_apply,Finsupp.add_apply] at h
    rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_pow,Nat.factorization_pow,
      Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul]
    omega

theorem full4_decompose_delta {n : ℕ} (hn : 0 < n) (hf : Nat.Full 4 n) :
    ∃ x y z w : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < w ∧ Squarefree (y*z*w) ∧
      n = x^4 * (y^5 * (z^6 * w^7)) ∧ delta780 n = y*z^2*w^3 := by
  obtain ⟨x,y,z,w,hx,hy,hz,hw,hs,he⟩ := full4_decompose hn hf
  exact ⟨x,y,z,w,hx,hy,hz,hw,hs,he,delta780_of_split hn hy hz hw hs he⟩

end Erdos939
