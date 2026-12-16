import ab.Direct780
import BatchData
namespace Erdos939.Batch
theorem walk_eq (j n fuel lo hi : Nat) : walk j n fuel lo hi = Strip.walk j n fuel lo hi := by
  induction fuel generalizing lo hi with
  | zero => rfl
  | succ fuel ih => simp only [walk,Strip.walk,ih]
theorem same (n : Nat) : possible n = Strip.possible n := by
  simp only [possible,Strip.possible,hits,Strip.hits,hit4,Strip.hit4,hit5,Strip.hit5,hit6,Strip.hit6,
    hit7,Strip.hit7,walk_eq]
  rfl
theorem works {s m : Nat} {X Y xs ys : List Nat} {qs : List Block}
    (hs : s ≤ 1) (source : X.filter (less m) = xs) (target : Y = ys)
    (h : covers m ys qs = true) (good : ∀ q ∈ qs, Ready s xs ys q) :
    Strip.Clear s X Y := by
  intro x hx y hy hit
  rw [target] at hy
  obtain ⟨d,lt,full,_,hd,eq,co,l,r⟩ := hit
  obtain ⟨small,any⟩ := (Bool.and_eq_true ..).mp (List.all_eq_true.mp h y hy)
  obtain ⟨q,hq,hslot⟩ := List.any_eq_true.mp any
  have base : x ∈ xs := by
    rw [←source]
    exact List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (lt_trans (by omega : x < y) (Nat.blt_eq.mp small))⟩
  obtain ⟨ok,proof⟩ := good q hq
  obtain ⟨ax,ay⟩ := (Bool.and_eq_true ..).mp ok
  have keep : eligible s q x = true := by
    have inc := hslot
    simp only [inside,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,Nat.beq_eq] at inc
    obtain ⟨⟨lo,hi⟩,hg⟩ := inc
    have gd : q.g ∣ y := hg ▸ Nat.gcd_dvd_left y q.m
    have cop := Nat.eq_one_of_dvd_coprimes co (Nat.gcd_dvd_left x q.g)
      ((Nat.gcd_dvd_right x q.g).trans gd)
    simp only [eligible, Nat.beq_eq, cop, and_true, Bool.and_eq_true]
    split <;> simp only [Bool.and_eq_true,Nat.blt_eq] <;> omega
  have a : x ∈ q.xs := by
    rw [←beq_iff_eq.mp ax]
    exact List.mem_filter.mpr ⟨base,keep⟩
  have b : y ∈ q.ys.flatten := by
    rw [←beq_iff_eq.mp ay]
    exact List.mem_filter.mpr ⟨hy,hslot⟩
  obtain ⟨w,hw,b'⟩ := List.mem_flatten.mp b
  have u := proof w hw
  have accept := Strip.possible_ok (by omega : 0<16*d) lt full
  have hdif : Nat.sub y x = 16*d := by change y-x=16*d; omega
  have cop := Nat.beq_eq.mpr co.gcd_eq_one
  rcases (show s=0 ∨ s=1 by omega) with h0|h1
  · subst s
    change (w.all fun y => q.xs.all fun x => pair0 x y) = true at u
    have z := List.all_eq_true.mp (List.all_eq_true.mp u y b') x a
    rw [pair0,Nat.blt_eq.mpr (by omega : x<y),Nat.blt_eq.mpr (by omega : y<x+x),cop,hdif,same,accept] at z
    contradiction
  · subst s
    change (w.all fun y => q.xs.all fun x => pair1 x y) = true at u
    have z := List.all_eq_true.mp (List.all_eq_true.mp u y b') x a
    rw [pair1,Nat.blt_eq.mpr (by omega : x+x<y),cop,hdif,same,accept] at z
    contradiction
#print axioms works
end Erdos939.Batch
