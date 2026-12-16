import Gap780

namespace Erdos939

theorem full_even_sixteen780 {b : ℕ} (hb : 0 < b) (fb : Nat.Full 4 b)
    (ev : 2 ∣ b) : 16 ∣ b :=
  fb 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,ev,hb.ne'⟩)

private theorem power16_780 (x : ℕ) : x^4 % 16 = 0 ∨ x^4 % 16 = 1 := by
  have h : ∀ r : Fin 16, r.val^4 % 16 = 0 ∨ r.val^4 % 16 = 1 := by decide +kernel
  rw [Nat.pow_mod]
  exact h ⟨x%16,Nat.mod_lt _ (by decide)⟩

/-- On a nonzero residue class of b/16 modulo 16, the remainder is known. -/
theorem shifted_delta780 {b : ℕ} (hb : 0 < b) (h16 : 16 ∣ b) :
    (b/16)%16 = 0 ∨ delta780 b % 16 = (b/16)%16 := by
  have he := delta780_spec b
  generalize Nat.floorRoot 4 b = t at he
  have h : 2 ∣ t := by
    by_contra h
    have hd : 2^4 ∣ delta780 b * t^4 := by rw [←he]; exact h16
    have hx := ((Nat.prime_two.coprime_iff_not_dvd.mpr h).pow_left 4).pow_right 4
    have h4 := hx.dvd_of_dvd_mul_right hd
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (delta780_pos hb).ne').mp h4
    have hlt := delta780_small b 2 Nat.prime_two
    omega
  obtain ⟨u,hu⟩ := h
  have h' : b/16 = delta780 b * u^4 := by
    rw [hu,show delta780 b*(2*u)^4 = delta780 b*u^4*16 by ring] at he
    omega
  rw [h', Nat.mul_mod]
  rcases power16_780 u with hz|ho
  · left; simp [hz]
  · right; simp [ho]

/-- Necessary tests for a trial value of δ(b). The last congruence is used
only if the largest term is a fourth power. -/
def feasible780 (s d : ℕ) (pure : Bool) (k : ℕ) : Bool :=
  (s == 0 || k%16 == s) && (!pure || (1 < k && k%d == 1%d))

def first780 (s d : ℕ) (pure : Bool) : ℕ → ℕ → ℕ
  | 0, k => k
  | fuel+1, k =>
    if feasible780 s d pure k then k else first780 s d pure fuel (k+1)

private theorem first780_le {s d x : ℕ} {pure : Bool}
    (hx : feasible780 s d pure x = true) (fuel k : ℕ) (hk : k ≤ x) :
    first780 s d pure fuel k ≤ x := by
  induction fuel generalizing k with
  | zero => exact hk
  | succ f ih =>
    rw [first780]
    split
    · exact hk
    · rename_i no
      exact ih _ (by have : k ≠ x := by rintro rfl; contradiction
                     omega)

def lower780 (a b : ℕ) (pure : Bool) : ℕ :=
  first780 ((b/16)%16) (a.gcd 240) pure 240 1

theorem lower780_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (co : a.Coprime b) (fa : Nat.Full 4 a) (fb : Nat.Full 4 b)
    (bound : a+b < 2^74) (ev : 2 ∣ b) (pure : Bool)
    (he : pure = true → delta780 (a+b) = 1) : lower780 a b pure ≤ delta780 b := by
  refine first780_le ?_ _ _ (delta780_pos hb)
  have hr := shifted_delta780 hb (full_even_sixteen780 hb fb ev)
  simp only [feasible780,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
  refine ⟨hr,?_⟩
  cases pure
  · exact .inl rfl
  · have hc := he rfl
    have hd := deltas_congruent780 co
    rw [hc] at hd
    have hn : delta780 b ≠ 1 := fun h => notBothDeltaOne780 ha hb co fa bound h hc
    have hp := delta780_pos hb
    exact .inr ⟨by omega,hd⟩

#print axioms lower780_le
end Erdos939
