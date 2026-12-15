import Erdos939PowerfulSums.Defs
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Positivity

/-!
A direct list of fourth-full positive integers below an exclusive bound.
The decomposition uses a squarefree product y*z*w. No coprimality restriction
is placed on x, so repeated fourth powers of a coefficient prime are allowed.
-/

namespace Erdos939

private theorem splitPrime780 (p e : ℕ) (h : 4 ≤ e) :
    ∃ x y z w : ℕ, p^e = x^4 * (y^5 * (z^6 * w^7)) ∧ y*z*w ∣ p := by
  have hor : e % 4 = 0 ∨ e % 4 = 1 ∨ e % 4 = 2 ∨ e % 4 = 3 := by omega
  rcases hor with h0 | h1 | h2 | h3
  · refine ⟨p^(e/4), 1, 1, 1, ?_, by simp⟩
    simp only [one_pow, mul_one, ← pow_mul]
    exact congrArg (p ^ ·) (by omega)
  · refine ⟨p^(e/4-1), p, 1, 1, ?_, by simp⟩
    simp only [one_pow, mul_one, ← pow_mul, ← pow_add]
    exact congrArg (p ^ ·) (by omega)
  · refine ⟨p^(e/4-1), 1, p, 1, ?_, by simp⟩
    simp only [one_pow, mul_one, one_mul, ← pow_mul, ← pow_add]
    exact congrArg (p ^ ·) (by omega)
  · refine ⟨p^(e/4-1), 1, 1, p, ?_, by simp⟩
    simp only [one_pow, one_mul, ← pow_mul, ← pow_add]
    exact congrArg (p ^ ·) (by omega)

private theorem splitProd780 (e : ℕ → ℕ) (s : Finset ℕ) (h : ∀ p ∈ s, 4 ≤ e p) :
    ∃ x y z w : ℕ, (∏ p ∈ s, p ^ e p) = x^4 * (y^5 * (z^6 * w^7)) ∧
        y*z*w ∣ ∏ p ∈ s, p := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,1,1,1,by simp⟩
  | @insert p s hp ih =>
    obtain ⟨x,y,z,w,hxy,hd⟩ := ih fun q hq => h q (Finset.mem_insert_of_mem hq)
    obtain ⟨a,b,c,d,hp',hd'⟩ := splitPrime780 p (e p) (h p (Finset.mem_insert_self _ _))
    refine ⟨a*x,b*y,c*z,d*w,?_,?_⟩
    · rw [Finset.prod_insert hp, hp', hxy]
      simp only [mul_pow]
      ac_rfl
    · rw [Finset.prod_insert hp, show b*y*(c*z)*(d*w) = b*c*d*(y*z*w) by ac_rfl]
      exact Nat.mul_dvd_mul hd' hd

/-- Canonical shape. This lemma only needs existence. -/
theorem full4_decompose {n : ℕ} (hn : 0 < n) (hf : Nat.Full 4 n) :
    ∃ x y z w : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < w ∧
      Squarefree (y*z*w) ∧ n = x^4 * (y^5 * (z^6 * w^7)) := by
  have h : ∀ p ∈ n.primeFactors, 4 ≤ n.factorization p := fun p hp =>
    ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hn.ne').mp (hf p hp)
  obtain ⟨x,y,z,w,he,hd⟩ := splitProd780 n.factorization n.primeFactors h
  have he' := (Nat.prod_factorization_pow_eq_self hn.ne').symm.trans he
  have hs : Squarefree (∏ p ∈ n.primeFactors, p) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun _ hp _ hq hpq => ?_)
      fun _ hp => (Nat.prime_of_mem_primeFactors hp).squarefree
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
      (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)).mpr hpq)
  have hne := hn.ne'
  rw [he'] at hne
  simp only [ne_eq, mul_eq_zero, pow_eq_zero_iff, OfNat.ofNat_ne_zero, not_false_eq_true,
    not_or] at hne
  exact ⟨x,y,z,w,Nat.pos_of_ne_zero hne.1,Nat.pos_of_ne_zero hne.2.1,
    Nat.pos_of_ne_zero hne.2.2.1,Nat.pos_of_ne_zero hne.2.2.2,hs.squarefree_of_dvd hd,he'⟩

/-- Tail-recursive positive e-th roots up to the inclusive budget. -/
def rootsAux780 (e budget : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | fuel+1, i, acc =>
    if i^e ≤ budget then rootsAux780 e budget fuel (i+1) (i::acc) else acc

def roots780 (e budget : ℕ) : List ℕ := rootsAux780 e budget budget 1 []

private theorem rootsAux780_complete {e budget j : ℕ} (fuel i : ℕ) (acc : List ℕ)
    (h : j ∈ acc ∨ i ≤ j ∧ j < i + fuel ∧ j^e ≤ budget) :
    j ∈ rootsAux780 e budget fuel i acc := by
  induction fuel generalizing i acc with
  | zero =>
    rw [rootsAux780]
    exact h.resolve_right (by omega)
  | succ fuel ih =>
    rw [rootsAux780]
    split
    · apply ih
      rcases h with h | ⟨h1,h2,h3⟩
      · exact .inl (List.mem_cons.mpr (.inr h))
      · by_cases hej : j = i
        · exact .inl (List.mem_cons.mpr (.inl hej))
        · exact .inr ⟨by omega,by omega,h3⟩
    · rename_i hi
      exact h.resolve_right fun hj => hi ((Nat.pow_le_pow_left hj.1 e).trans hj.2.2)

theorem roots780_complete {e budget j : ℕ} (he : 0 < e) (hj : 0 < j)
    (h : j^e ≤ budget) : j ∈ roots780 e budget :=
  rootsAux780_complete _ _ _ (.inr ⟨hj, by have := (Nat.le_self_pow he.ne' j).trans h; omega, h⟩)

/-- Square divisibility test, stopping when d² exceeds the input. -/
def squarefreeAux780 (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel+1, d =>
    if n < d*d then true
    else if n % (d*d) = 0 then false else squarefreeAux780 n fuel (d+1)

def squarefree780 (n : ℕ) : Bool := squarefreeAux780 n n 2

private theorem squarefree780_complete {n : ℕ} (h : Squarefree n) : squarefree780 n = true := by
  suffices ∀ fuel d, 2 ≤ d → squarefreeAux780 n fuel d = true from this n 2 le_rfl
  intro fuel
  induction fuel with
  | zero => simp [squarefreeAux780]
  | succ fuel ih =>
    intro d hd
    have hn : n % (d*d) ≠ 0 := by
      intro hz
      have := Nat.isUnit_iff.mp (h d (Nat.dvd_of_mod_eq_zero hz))
      omega
    rw [squarefreeAux780]
    split
    · rfl
    · exact ih (d+1) (by omega)

def coefficients780 (budget : ℕ) : List ℕ :=
  (roots780 7 budget).flatMap fun w =>
  (roots780 6 (budget / w^7)).flatMap fun z =>
  ((roots780 5 (budget / (z^6*w^7))).filter fun y => squarefree780 (y*z*w)).map
    fun y => y^5 * (z^6 * w^7)

/-- Both arguments are exclusive bounds, for n and its coefficient respectively. -/
def enumerate4With (bound cap : ℕ) : List ℕ :=
  (coefficients780 (min (bound-1) (cap-1))).flatMap fun c =>
    (roots780 4 ((bound-1) / c)).map fun x => x^4*c

def enumerate4 (bound : ℕ) : List ℕ := enumerate4With bound bound

theorem mem_coefficients780 {y z w budget : ℕ} (hy : 0 < y) (hz : 0 < z) (hw : 0 < w)
    (hs : Squarefree (y*z*w)) (hb : y^5 * (z^6 * w^7) ≤ budget) :
    y^5 * (z^6 * w^7) ∈ coefficients780 budget := by
  have hzw := (Nat.le_mul_of_pos_left _ (by positivity : 0 < y^5)).trans hb
  have hw' := (Nat.le_mul_of_pos_left _ (by positivity : 0 < z^6)).trans hzw
  exact List.mem_flatMap.mpr ⟨w, roots780_complete (by decide) hw hw',
    List.mem_flatMap.mpr ⟨z, roots780_complete (by decide) hz
      ((Nat.le_div_iff_mul_le (by positivity)).mpr hzw),
    List.mem_map.mpr ⟨y, List.mem_filter.mpr ⟨roots780_complete (by decide) hy
      ((Nat.le_div_iff_mul_le (by positivity)).mpr hb), squarefree780_complete hs⟩, rfl⟩⟩⟩

theorem mem_enumerate4With {n bound cap x y z w : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hw : 0 < w) (hs : Squarefree (y*z*w))
    (he : n = x^4 * (y^5 * (z^6 * w^7))) (hb : n < bound) (hc : y^5 * (z^6 * w^7) < cap) :
    n ∈ enumerate4With bound cap := by
  have hb' : x^4 * (y^5 * (z^6 * w^7)) ≤ bound - 1 := by omega
  have hcb := (Nat.le_mul_of_pos_left _ (by positivity : 0 < x^4)).trans hb'
  exact List.mem_flatMap.mpr ⟨_, mem_coefficients780 hy hz hw hs (le_min hcb (by omega)),
    List.mem_map.mpr ⟨x, roots780_complete (by decide) hx
      ((Nat.le_div_iff_mul_le (by positivity)).mpr hb'),he.symm⟩⟩

theorem mem_enumerate4 {n bound : ℕ} (hn : 0 < n) (hb : n < bound) (hf : Nat.Full 4 n) :
    n ∈ enumerate4 bound := by
  obtain ⟨x,y,z,w,hx,hy,hz,hw,hs,he⟩ := full4_decompose hn hf
  apply mem_enumerate4With hx hy hz hw hs he hb
  rw [he] at hb
  exact Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by positivity)) hb

end Erdos939
