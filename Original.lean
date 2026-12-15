import Statement780

/-! A direct statement check, spelling out all the predicates without depending
    on the spelling of Full or Erdos939Sums. The finite set has distinct
    summands. The gcd is the collective gcd. -/
namespace Original939

theorem main_negative :
    ¬ (∀ r : ℕ, r ≥ 4 → ∃ s : Finset ℕ,
      s.card = r - 2 ∧ s.gcd id = 1 ∧
      (∀ p ∈ (∑ n ∈ s, n).primeFactors, p ^ r ∣ ∑ n ∈ s, n) ∧
      ∀ n ∈ s, 0 < n ∧ ∀ p ∈ n.primeFactors, p ^ r ∣ n) := by
  intro h
  exact Erdos939.erdos_939 fun r hr => h r hr

theorem no_sum (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (cop : Nat.gcd a b = 1) (fa : ∀ p ∈ a.primeFactors, p^4 ∣ a)
    (fb : ∀ p ∈ b.primeFactors, p^4 ∣ b)
    (fc : ∀ p ∈ (a+b).primeFactors, p^4 ∣ a+b) : False :=
  Erdos939.noPrimitivePair (r:=4) (c:=a+b) le_rfl ha hb
    (Nat.coprime_iff_gcd_eq_one.mpr cop) rfl fa fb fc

#print axioms main_negative
#print axioms no_sum
end Original939
