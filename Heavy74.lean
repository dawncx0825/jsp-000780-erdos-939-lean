import Labels74
import Even780

namespace Erdos939.Cover
open OAI.NumberTheory.Beal.Cyclic

private theorem fourth_full (j v : Nat) (h : 4 ≤ j) : Nat.Full 4 (v^j) :=
  fun p hp => (pow_dvd_pow p h).trans (fullPow j v p hp)

theorem values_full {s r t a : Nat} (ha : a ∈ values s r t) :
    Nat.Full 4 a ∧ (t=0 → ∃ u : Nat, a=u^4) := by
  rw [values_eq] at ha
  obtain ⟨_,hp,hx⟩ := List.mem_flatMap.mp ha
  obtain ⟨p,hpp,rfl⟩ := List.mem_map.mp hp
  obtain ⟨hf,hr⟩ := List.mem_filter.mp hpp
  obtain ⟨w,_,hw⟩ := List.mem_flatMap.mp hf
  obtain ⟨z,_,hz⟩ := List.mem_flatMap.mp hw
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hz
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hx
  constructor
  · exact fullMul (fullPow 4 x) (fullMul (fourth_full 5 y (by decide))
      (fullMul (fourth_full 6 z (by decide)) (fourth_full 7 w (by decide))))
  · rintro rfl
    have ht : tagOf y z w=0 :=
      Nat.beq_eq.mp ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp hr).1).1
    have e : y=1 ∧ w=1 := by
      by_contra h
      simp [tagOf,h] at ht
    have ez : z=1 := by simpa [tagOf,e.1,e.2] using ht
    exact ⟨x,by simp [e.1,e.2,ez]⟩

/-- With a sufficiently small fourth-power-free part, any odd prime in
    that part must occur to at least the fourth power in the full term. -/
theorem small_support {e lim : Nat} (hp : 0 < e) (hf : Nat.Full 4 e)
    (h : delta780 e < lim) (ne : delta780 e ≠ 1) :
    (∃ p : Nat, p.Prime ∧ p≠2 ∧ p<lim ∧ p^4 ∣ e) ∨
    ∃ v : Nat, e=2*v^4 ∨ e=4*v^4 ∨ e=8*v^4 := by
  by_cases b : ∃ p : Nat, p.Prime ∧ p≠2 ∧ p ∣ delta780 e
  · obtain ⟨p,hp',h2,hd⟩ := b
    have d := hd.trans (show delta780 e ∣ e from ⟨_,delta780_spec e⟩)
    exact .inl ⟨p,hp',h2,(Nat.le_of_dvd (delta780_pos hp) hd).trans_lt h,
      hf p (Nat.mem_primeFactors.mpr ⟨hp',d,hp.ne'⟩)⟩
  · have hd : delta780 e ∣ 8 := by
      apply (Nat.factorization_le_iff_dvd (delta780_pos hp).ne' (by decide : (8:Nat)≠0)).mp
      intro p
      by_cases p2 : p=2
      · subst p
        exact (delta780_small e 2 Nat.prime_two).trans ((Nat.prime_two.pow_dvd_iff_le_factorization (by decide : (8:Nat)≠0)).mp (by decide))
      · by_cases pp : p.Prime
        · have nd : ¬ p ∣ delta780 e := fun d => b ⟨p,pp,p2,d⟩
          rw [Nat.factorization_eq_zero_of_not_dvd nd]
          exact Nat.zero_le _
        · rw [Nat.factorization_eq_zero_of_not_prime _ pp]
          exact Nat.zero_le _
    have hh : delta780 e=2 ∨ delta780 e=4 ∨ delta780 e=8 := by
      have hh : ∀ a : Fin 9, a.val ∣ 8 → a.val ≠ 1 →
          a.val=2 ∨ a.val=4 ∨ a.val=8 := by decide +kernel
      exact hh ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd ne
    right
    refine ⟨Nat.floorRoot 4 e,?_⟩
    have he := delta780_spec e
    rcases hh with h2|h4|h8
    · rw [h2] at he;exact .inl he
    · rw [h4] at he;exact .inr (.inl he)
    · rw [h8] at he;exact .inr (.inr he)

set_option maxHeartbeats 800000 in
theorem heavy_case (g : Global Shape.Local)
    {r t x y lim : Nat} (hx : x ∈ values 0 r t) (hy : y ∈ values 2 r 0)
    (hit : Erdos939.Strip.Hit 1 x y) (big : 2^79 ≤ (y-x)*lim^2) :
    (∃ p : Nat, p.Prime ∧ p≠2 ∧ p<lim ∧ p^4 ∣ y-x) ∨
    ∃ v : Nat, y-x=2*v^4 ∨ y-x=4*v^4 ∨ y-x=8*v^4 := by
  have fx := (values_full hx).1
  obtain ⟨fy,py⟩ := values_full hy
  obtain ⟨w,hw⟩ := py rfl
  obtain ⟨d,_,fe,hx',hd,rfl,co,_,lt⟩ := hit
  rw [Nat.add_sub_cancel_left] at big ⊢
  have cop := Nat.coprime_self_add_right.mp co
  have hb := lt rfl
  have ev : 2 ∣ 16*d := by omega
  have wt := even_b780 g hx' hb cop fx fe fy ev
  have dep : bDepth780 (16*d) ≤ 79 := by unfold bDepth780;split_ifs <;> decide
  have wt' := wt.trans_le (Nat.pow_le_pow_right (by decide) dep)
  have z := (weighted_bound g hx' hb cop fx fe fy).1
  have bound := (Nat.le_mul_of_pos_right (x+16*d)
    (by have := delta780_pos (by omega : 0<x+16*d);positivity : 0<delta780 (x+16*d)^2)).trans_lt z
  apply small_support (by omega) fe
  · by_contra! high
    exact (not_lt.mpr big) (lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left high 2)) wt')
  · intro one
    have pure : 16*d = (Nat.floorRoot 4 (16*d))^4 := by
      simpa only [one,one_mul] using delta780_spec (16*d)
    exact noTwoFourth780 hx' (by omega) cop fx bound pure hw

#print axioms values_full
#print axioms small_support
#print axioms heavy_case
end Erdos939.Cover
