import Delta780

/-!
List for the conditional bound n * δ(n)^2 < bound. The fourth-power-free
factor need not be evaluated by trial division during enumeration.
-/

namespace Erdos939

def weightedCoefficients780 (budget : ℕ) : List (ℕ × ℕ) :=
  (roots780 13 budget).flatMap fun w =>
  (roots780 10 (budget / w^13)).flatMap fun z =>
  ((roots780 7 (budget / (z^10*w^13))).filter fun y => squarefree780 (y*z*w)).map
    fun y => (y^5 * (z^6 * w^7), y^7 * (z^10 * w^13))

def enumerate4Weighted (bound : ℕ) : List ℕ :=
  (weightedCoefficients780 (bound-1)).flatMap fun t =>
    (roots780 4 ((bound-1) / t.2)).map fun x => x^4*t.1

theorem mem_weightedCoefficients780 {y z w budget : ℕ}
    (hy : 0 < y) (hz : 0 < z) (hw : 0 < w) (hs : Squarefree (y*z*w))
    (hb : y^7 * (z^10 * w^13) ≤ budget) :
    (y^5 * (z^6 * w^7), y^7 * (z^10 * w^13)) ∈ weightedCoefficients780 budget := by
  have hzw := (Nat.le_mul_of_pos_left _ (by positivity : 0 < y^7)).trans hb
  have hw' := (Nat.le_mul_of_pos_left _ (by positivity : 0 < z^10)).trans hzw
  have hsq : squarefree780 (y*z*w) = true := by
    generalize y*z*w = n at *
    suffices ∀ fuel d, 2 ≤ d → squarefreeAux780 n fuel d = true from this n 2 le_rfl
    intro fuel
    induction fuel with
    | zero => simp [squarefreeAux780]
    | succ fuel ih =>
      intro d hd
      have hn : n % (d*d) ≠ 0 := by
        intro h
        have := Nat.isUnit_iff.mp (hs d (Nat.dvd_of_mod_eq_zero h))
        omega
      rw [squarefreeAux780]
      split
      · rfl
      · exact ih (d+1) (by omega)
  exact List.mem_flatMap.mpr ⟨w, roots780_complete (by decide) hw hw',
    List.mem_flatMap.mpr ⟨z, roots780_complete (by decide) hz
      ((Nat.le_div_iff_mul_le (by positivity)).mpr hzw),
    List.mem_map.mpr ⟨y, List.mem_filter.mpr ⟨roots780_complete (by decide) hy
      ((Nat.le_div_iff_mul_le (by positivity)).mpr hb), hsq⟩, rfl⟩⟩⟩

theorem mem_enumerate4Weighted {n bound : ℕ}
    (hn : 0 < n) (hb : n * delta780 n ^ 2 < bound) (hf : Nat.Full 4 n) :
    n ∈ enumerate4Weighted bound := by
  obtain ⟨x,y,z,w,hx,hy,hz,hw,hs,he,hd⟩ := full4_decompose_delta hn hf
  have hb' : x^4 * (y^7 * (z^10 * w^13)) ≤ bound - 1 := by
    have hm : n * delta780 n ^ 2 = x^4 * (y^7 * (z^10 * w^13)) := by rw [hd,he]; ring
    omega
  have hcb := (Nat.le_mul_of_pos_left _ (by positivity : 0 < x^4)).trans hb'
  exact List.mem_flatMap.mpr ⟨_, mem_weightedCoefficients780 hy hz hw hs hcb,
    List.mem_map.mpr ⟨x, roots780_complete (by decide) hx
      ((Nat.le_div_iff_mul_le (by positivity)).mpr hb'),he.symm⟩⟩

end Erdos939
