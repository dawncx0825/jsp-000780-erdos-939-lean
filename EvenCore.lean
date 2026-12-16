import Even780
import CertStep

namespace Erdos939.C62

def pairsC (l : GridC) := l.map fun t => (t.1,t.2.1)

theorem depth_eq (c : Nat) : capC c = 2 ^ cDepth780 c := by
  have modEq (m : Nat) : Nat.mod c m = c%m := rfl
  simp only [modEq,capC, cDepth780, Nat.beq_eq, Nat.dvd_iff_mod_eq_zero]
  split_ifs <;> rfl

theorem via_grid {l : GridC} (h : allC l)
    (he : weightedCoefficients780 (2^62-1) = pairsC l)
    {c : Nat} (cp : 0<c) (fc : Nat.Full 4 c) (e : 16 ∣ c)
    (w : c * delta780 c ^ 2 < 2 ^ cDepth780 c) : validC c = true ∧ extraC c = true := by
  obtain ⟨x,y,z,u,hx,hy,hz,hu,hs,eq,hd⟩ := full4_decompose_delta cp fc
  let d := y^5 * (z^6 * u^7)
  let D := y^7 * (z^10 * u^13)
  have ew : c * delta780 c ^ 2 = x^4*D := by rw [hd,eq]; unfold D; ring
  rw [ew] at w
  have le : cDepth780 c ≤ 62 := by unfold cDepth780; split_ifs <;> decide
  have wx := w.trans_le (Nat.pow_le_pow_right (by decide) le)
  have hl : D ≤ 2^62-1 := by
    have := (Nat.le_mul_of_pos_left D (by positivity : 0 < x^4)).trans_lt wx
    omega
  have mem : (d,D) ∈ pairsC l := by
    rw [← he]
    exact mem_weightedCoefficients780 hy hz hu hs hl
  obtain ⟨⟨d',D',s⟩,hm,eq'⟩ := List.mem_map.mp mem
  change (d',D') = (d,D) at eq'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq'
  have chk := h _ _ _ hm x hx wx
  change c = x^4*d at eq
  have ee : Nat.beq (Nat.mod c 16) 0 = true := Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd e)
  have hh : Nat.blt (x^4*D) (capC c) = true := Nat.blt_eq.mpr (by rwa [depth_eq])
  simp only [testC, ← eq,ee,hh,ite_true,Bool.and_eq_true] at chk
  exact chk

#print axioms via_grid
end Erdos939.C62
