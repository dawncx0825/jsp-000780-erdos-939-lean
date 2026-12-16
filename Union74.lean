import Labels74
namespace Erdos939.Folded
open Erdos939.Cover Erdos939.C62

private theorem bound_root {e i k b f : Nat} (hi : i%2=1) (h : k ∈ upto e b f i) :
    k%2=1 ∧ k^e≤b := by
  induction f generalizing i with
  | zero => simp [upto] at h
  | succ f ih =>
    rw [upto] at h
    split at h
    · rename_i hb
      rcases List.mem_cons.mp h with rfl|hm
      · exact ⟨hi,Nat.ble_eq.mp hb⟩
      · exact ih (by omega) hm
    · simp at h

theorem to_zero {s r t x : Nat} (hx : x ∈ values s r t) (small : x<2^73) :
    x ∈ values 0 r t := by
  rw [values_eq] at hx ⊢
  obtain ⟨p,hp,hn⟩ := List.mem_flatMap.mp hx
  obtain ⟨⟨c,d,v⟩,hf,rfl⟩ := List.mem_map.mp hp
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hn
  obtain ⟨wo,lim⟩ := bound_root (by decide) hw
  change w^4 ≤ window s c d at lim
  change w^4*c < 2^73 at small
  have we : weight s ≤ weight 0 := by unfold weight;split <;> simp <;> split <;> decide
  have wc : 0<c := by
    by_contra! h
    have e : c=0 := by omega
    rw [e] at lim
    have h0 := lim.trans (min_le_left _ _)
    simp only [Nat.div_zero] at h0
    have : 0<w^4 := pow_pos (by omega) _
    omega
  have cap : w^4 ≤ window 0 c d :=
    le_min ((Nat.le_div_iff_mul_le wc).mpr (by change w^4*c ≤ 2^73-1; omega))
      ((lim.trans (min_le_right _ _)).trans (Nat.div_le_div_right we))
  have one : 1 ≤ w^4 := Nat.one_le_pow _ _ (by omega)
  obtain ⟨hf,ht⟩ := List.mem_filter.mp hf
  refine List.mem_flatMap.mpr ⟨(c,window 0 c d),List.mem_map.mpr
    ⟨(c,d,v),List.mem_filter.mpr ⟨hf,(Bool.and_eq_true ..).mpr
      ⟨((Bool.and_eq_true ..).mp ht).1,Nat.ble_eq.mpr (one.trans cap)⟩⟩,rfl⟩,
      List.mem_map.mpr ⟨w,mem_roots (by decide) wo cap,rfl⟩⟩

#print axioms to_zero
end Erdos939.Folded
