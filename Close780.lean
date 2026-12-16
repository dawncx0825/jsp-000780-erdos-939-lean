import Apply
import WeightedGen780

namespace Erdos939
open OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Fiber

/-- Both bounds exclusive. The first is on the integer itself and the
second on the integer multiplied by its fourth-power-free part squared. -/
def enumerate4Joint (bound weighted : ℕ) : List ℕ :=
  (weightedCoefficients780 (weighted-1)).flatMap fun t =>
    (roots780 4 (min ((bound-1) / t.1) ((weighted-1) / t.2))).map fun x => x^4*t.1

theorem mem_enumerate4Joint {n bound weighted : ℕ}
    (hn : 0 < n) (hb : n < bound) (hwgt : n * delta780 n ^ 2 < weighted)
    (hf : Nat.Full 4 n) : n ∈ enumerate4Joint bound weighted := by
  obtain ⟨x,y,z,w,hx,hy,hz,hw,hs,he,hd⟩ := full4_decompose_delta hn hf
  have hb' : x^4 * (y^5 * (z^6 * w^7)) ≤ bound - 1 := by omega
  have hw' : x^4 * (y^7 * (z^10 * w^13)) ≤ weighted - 1 := by
    have hm : n * delta780 n ^ 2 = x^4 * (y^7 * (z^10 * w^13)) := by rw [hd,he]; ring
    omega
  have hcb := (Nat.le_mul_of_pos_left _ (by positivity : 0 < x^4)).trans hw'
  exact List.mem_flatMap.mpr ⟨_, mem_weightedCoefficients780 hy hz hw hs hcb,
    List.mem_map.mpr ⟨x, roots780_complete (by decide) hx (le_min
      ((Nat.le_div_iff_mul_le (by positivity)).mpr hb')
      ((Nat.le_div_iff_mul_le (by positivity)).mpr hw')),he.symm⟩⟩

/-- Every witness is covered, with optional extra conditions for each ratio. -/
structure Remaining780 (a b : ℕ) : Prop where
  pos : 0 < a
  lt : a < b
  cop : Nat.Coprime a b
  left : a ∈ enumerate4 (2^73)
  middle : b ∈ enumerate4Joint (2^74) (2^91)
  right : a+b ∈ enumerate4Weighted (2^74)
  band : ∀ {n m : ℕ} {R : ℝ}, Band n m R → n*a ≤ b →
    a+b ∈ enumerate4Weighted (2^m) ∧ b ∈ enumerate4Joint (2^74) (2^m)

theorem triple_to_remaining780 (g : Global Shape.Local) (h : Triple) :
    ∃ a b : ℕ, Remaining780 a b := by
  obtain ⟨a,b,ha,hab,co,fa,fb,fc⟩ := h
  have hb := ha.trans hab
  have hc : 0 < a+b := by omega
  have ⟨wc,wb⟩ := weighted_bound g ha hab co fa fb fc
  have dc := delta780_pos hc
  have hc' := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) wc
  refine ⟨a,b,ha,hab,co,mem_enumerate4 ha (by omega) fa,
    mem_enumerate4Joint hb (by omega) wb fb,mem_enumerate4Weighted hc wc fc,?_⟩
  intro n m R table le
  have ⟨wc',wb'⟩ := weighted_band g ha hab co fa fb fc table le
  exact ⟨mem_enumerate4Weighted hc wc' fc,mem_enumerate4Joint hb (by omega) wb' fb⟩

theorem negative_of_remaining780 (g : Global Shape.Local)
    (cert : ∀ a b : ℕ, Remaining780 a b → False) :
    ¬ (∀ r ≥ 4, (Erdos939Sums r).Nonempty) := by
  intro h
  obtain ⟨a,b,hr⟩ := triple_to_remaining780 g (main_iff_triple.mp h)
  exact cert a b hr

#print axioms triple_to_remaining780
#print axioms negative_of_remaining780
end Erdos939
