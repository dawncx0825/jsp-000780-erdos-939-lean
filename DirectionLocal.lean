module
public import Pair
import OAI.NumberTheory.Beal.Numerics

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.Fiber
open Real Shape
variable {p : Nat.Primes} {X Y r : PadicAlgCl p.val} {t : ℝ}

private theorem active_short (hp : p.val = 2)
    (ht : 4 ≤ t) (h : JExact (r - ε true) (t-1) (t-1-1)) :
    square.Local p four.q r
      (2 + if t < 5 then 0 else if t < 6 then 0.999 else
        if t < 7 then 1.94 else (t-3)*0.6999) := by
  have hm : square.vd p.val < t-1 - square.wild p.val := by
    simp [vd,wild,n,hp]; linarith
  have de : square.depth p.val true (t-1) = t-3 := by
    simp [depth,vf,vd,wild,n,hp]; ring
  have vf' : square.vf p.val true = 1 := by simp [vf,vd,wild,n,hp]
  split_ifs with h1 h2 h3
  · refine Local.light true h.bound hm ?_
    rw [de,vf',min_eq_left (by linarith : 0 ≤ t-3-1)]
    norm_num
  · refine Local.active true (29/16) 1 h.bound hm (by rw [de]; linarith)
      (by rw [de]; linarith) (by norm_num) (by norm_num) ?_
    simp only [vf',score,q,weightLog]
    beal_num
  · refine Local.active true 3 2 h.bound hm (by rw [de]; linarith)
      (by rw [de]; linarith) (by norm_num) (by norm_num) ?_
    simp only [vf',score,q,weightLog]
    beal_num
  · refine Local.scaled true (t-3) (3/4) 0.6999 h.bound hm (by linarith)
      (by norm_num) (by norm_num) de.ge (by rw [de]; linarith) ?_ (by rw [vf']; norm_num)
    simp only [score,q,weightLog]
    beal_num

private theorem active_long (hp : p.val = 2)
    (ht : 4 ≤ t) (h : JExact (r - ε false) (t-1) (t-1-1)) :
    square.Local p four.q r
      (1 + if t < 5 then 0.526 else if t < 6 then 1.053 else
        if t < 7 then 1.57 else (t-2)*0.4121) := by
  have hm : square.vd p.val < t-1 - square.wild p.val := by
    simp [vd,wild,n,hp]; linarith
  have de : square.depth p.val false (t-1) = t-2 := by
    simp [depth,vf,vd,wild,n,hp]; ring
  have vf' : square.vf p.val false = 1/2 := by simp [vf,vd,wild,n,hp]
  split_ifs with h1 h2 h3
  · refine Local.active false (10/7) 1 h.bound hm (by rw [de]; linarith)
      (by rw [de]; linarith) (by norm_num) (by norm_num) ?_
    simp only [vf',score,q,weightLog]
    beal_num
  · refine Local.active false (20/7) 2 h.bound hm (by rw [de]; linarith)
      (by rw [de]; linarith) (by norm_num) (by norm_num) ?_
    simp only [vf',score,q,weightLog]
    beal_num
  · refine Local.active false 4 3 h.bound hm (by rw [de]; linarith)
      (by rw [de]; linarith) (by norm_num) (by norm_num) ?_
    simp only [vf',score,q,weightLog]
    beal_num
  · refine Local.scaled false (t-2) (4/5) 0.4121 h.bound hm (by linarith)
      (by norm_num) (by norm_num) de.ge (by rw [de]; linarith) ?_ (by rw [vf']; norm_num)
    simp only [score,q,weightLog]
    beal_num

def Toll (m : ℕ) (h : ℝ) : Prop :=
    0.493 ≤ h ∨ (5 ≤ m ∧ 0.218 ≤ h) ∨ (6 ≤ m ∧ 0.094 ≤ h) ∨ (7 ≤ m ∧ 0 ≤ h)

variable {h : ℝ} {b d : ℕ}
private theorem short_cost (hb : 3 ≤ b) (hd : d ≤ 1) (lt : Toll (b+d) h) :
    0.6999*b + 0.3927*d - h ≤
      (2 + if (b:ℝ)+1 < 5 then 0 else if (b:ℝ)+1 < 6 then 0.999 else
        if (b:ℝ)+1 < 7 then 1.94 else ((b:ℝ)+1-3)*0.6999) := by
  have hd' : (d:ℝ) ≤ 1 := by exact_mod_cast hd
  have hb' : (3:ℝ) ≤ b := by exact_mod_cast hb
  split_ifs with h1 h2 h3
  · have e : (b:ℝ) ≤ 3 := by norm_cast at h1; exact_mod_cast (show b ≤ 3 by omega)
    norm_cast at h1
    rcases lt with l|⟨l,_⟩|⟨l,_⟩|⟨l,_⟩ <;> first | omega | linarith
  · have e : (b:ℝ) ≤ 4 := by norm_cast at h2; exact_mod_cast (show b ≤ 4 by omega)
    norm_cast at h2
    rcases lt with l|⟨_,l⟩|⟨l,_⟩|⟨l,_⟩ <;> first | omega | linarith
  · have e : (b:ℝ) ≤ 5 := by norm_cast at h3; exact_mod_cast (show b ≤ 5 by omega)
    rcases lt with l|⟨_,l⟩|⟨_,l⟩|⟨_,l⟩ <;> linarith
  · rcases lt with l|⟨_,l⟩|⟨_,l⟩|⟨_,l⟩ <;> linarith

private theorem long_cost (hb : b ≤ 1) (hd : 3 ≤ d) (lt : Toll (b+d) h) :
    0.6999*b + 0.3927*d - h ≤
      (1 + if (d:ℝ)+1 < 5 then 0.526 else if (d:ℝ)+1 < 6 then 1.053 else
        if (d:ℝ)+1 < 7 then 1.57 else ((d:ℝ)+1-2)*0.4121) := by
  have hb' : (b:ℝ) ≤ 1 := by exact_mod_cast hb
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  split_ifs with h1 h2 h3
  · have e : (d:ℝ) ≤ 3 := by norm_cast at h1; exact_mod_cast (show d ≤ 3 by omega)
    norm_cast at h1
    rcases lt with l|⟨l,_⟩|⟨l,_⟩|⟨l,_⟩ <;> first | omega | linarith
  · have e : (d:ℝ) ≤ 4 := by norm_cast at h2; exact_mod_cast (show d ≤ 4 by omega)
    norm_cast at h2
    rcases lt with l|⟨_,l⟩|⟨l,_⟩|⟨l,_⟩ <;> first | omega | linarith
  · have e : (d:ℝ) ≤ 5 := by norm_cast at h3; exact_mod_cast (show d ≤ 5 by omega)
    norm_cast at h3
    rcases lt with l|⟨_,l⟩|⟨_,l⟩|⟨l,_⟩ <;> first | omega | linarith
  · rcases lt with l|⟨_,l⟩|⟨_,l⟩|⟨_,l⟩ <;> linarith

theorem directional (hb : JExact (r - ε true) b ((b:ℝ)-1))
    (hd : JExact (r - ε false) d ((d:ℝ)-1))
    (ht : 4 ≤ b+d) (hmin : min b d ≤ if p.val = 2 then 1 else 0)
    (tl : p.val = 2 → Toll (b+d) h) :
    square.Local p four.q r (0.6999*b + 0.3927*d - h * (if p.val = 2 then 1 else 0)) := by
  by_cases hp : p.val = 2
  · rw [ite_eq_left hp] at hmin ⊢
    rw [mul_one]
    rcases min_le_iff.mp hmin with e|e
    · have f : 3 ≤ d := by omega
      have fd : (3:ℝ) ≤ d := by exact_mod_cast f
      refine (active_long (r:=r) (t:=(d:ℝ)+1) hp (by linarith) ?_).mono (long_cost e f (tl hp))
      simpa using hd
    · have f : 3 ≤ b := by omega
      have fb : (3:ℝ) ≤ b := by exact_mod_cast f
      refine (active_short (r:=r) (t:=(b:ℝ)+1) hp (by linarith) ?_).mono (short_cost f e (tl hp))
      simpa using hb
  · rw [ite_eq_right hp] at hmin ⊢
    rw [mul_zero,sub_zero]
    have hw : square.wild p.val = 0 := by simp [wild,n,hp]
    rcases min_le_iff.mp hmin with e|e
    · obtain rfl : b = 0 := by omega
      have f : (4:ℝ) ≤ d := by exact_mod_cast (show 4 ≤ d by omega)
      refine Local.scaled false d (3/4) 0.3927 hd.bound ?_ (by positivity) (by norm_num)
        (by norm_num) ?_ ?_ ?_ ?_
      · simp [vd,hw]; linarith
      · simp [depth,vf,vd,hw]
      · simp [depth,vf,vd,hw]; linarith
      · simp [score,q,weightLog]; beal_num
      · simp [vf,vd,hw]; linarith
    · obtain rfl : d = 0 := by omega
      have f : (4:ℝ) ≤ b := by exact_mod_cast (show 4 ≤ b by omega)
      refine Local.scaled true b (3/4) 0.6999 hb.bound ?_ (by positivity) (by norm_num)
        (by norm_num) ?_ ?_ ?_ ?_
      · simp [vd,hw]; linarith
      · simp [depth,vf,vd,hw]
      · simp [depth,vf,vd,hw]; linarith
      · simp [score,q,weightLog]; beal_num
      · simp [vf,vd,hw]; linarith

end OAI.NumberTheory.Beal.Cyclic.Fiber
