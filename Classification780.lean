import Reduction

/-! Classification corresponding to Theorem 1 of Powerful sums in Erdős problem 939.
    The only input to this module is the four-full obstruction.
    The definitions, the binomial construction and the r=5 example are credited in
    Defs.lean, Binomial.lean and Reduction.lean, respectively. -/
namespace Erdos939

theorem fullMono780 {k a : ℕ} (hk : 4 ≤ k) (hf : Nat.Full k a) : Nat.Full 4 a :=
  fun p hp => (pow_dvd_pow p hk).trans (hf p hp)

theorem noPair780 (no4 : ¬Triple) {r a b c : ℕ} (hr : 4 ≤ r)
    (ha : 0 < a) (hb : 0 < b) (co : Nat.Coprime a b) (eq : a+b=c)
    (fa : Nat.Full r a) (fb : Nat.Full r b) (fc : Nat.Full r c) : False := by
  subst c
  have f := fullMono780 hr fa
  have g := fullMono780 hr fb
  have h := fullMono780 hr fc
  rcases lt_trichotomy a b with lt | he | gt
  · exact no4 ⟨a,b,ha,lt,co,f,g,h⟩
  · subst b
    have e : a = 1 := by simpa using co
    subst a
    have d : 2^4 ∣ (1+1 : ℕ) := h 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by decide, by decide⟩)
    revert d
    decide
  · exact no4 ⟨b,a,hb,gt,co.symm,g,f,by rwa [Nat.add_comm]⟩

theorem classification780 (no4 : ¬Triple) (r : ℕ) (hr : 4 ≤ r) :
    (Erdos939Sums r).Nonempty ↔ 5 ≤ r := by
  constructor
  · intro h
    by_contra! small
    have e : r = 4 := by omega
    subst r
    exact no4 (pair.mp h)
  · intro h
    rcases eq_or_lt_of_le h with e | e
    · exact e ▸ five
    · exact (abundantSums r (by omega)).nonempty

theorem answer780 (no4 : ¬Triple) :
    ¬ (∀ r ≥ 4, (Erdos939Sums r).Nonempty) :=
  fun h => no4 (pair.mp (h 4 le_rfl))

theorem not_all_finite780 :
    ¬ (∀ r ≥ 4, (Erdos939Sums r).Finite) :=
  fun h => abundantSums 6 (by decide) (h 6 (by decide))

#print axioms noPair780
#print axioms classification780
#print axioms answer780
#print axioms not_all_finite780
end Erdos939
