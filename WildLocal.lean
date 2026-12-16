module
public import Weighted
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

def Extra (m : ℕ) (δ : ℝ) : Prop :=
    δ ≤ 0.578 ∨ (5 ≤ m ∧ δ ≤ 0.700) ∨
    (6 ≤ m ∧ δ ≤ 0.790) ∨ (7 ≤ m ∧ δ ≤ 0.829)

theorem wild_pair (hp : p.val = 2) {m k : ℕ}
    {δ : ℝ} (raise : Extra m δ) (ht : 4 ≤ m) (hk : k ≤ 3) (hb : k = 0 ∨ k + 4 ≤ m)
    (hy : JExact Y 0 (0-1)) (hd : JExact (X-Y) m ((m:ℝ)-1))
    (hr : r ^ four.k = X / Y) :
    ∃ a b, four.s.Local p four.q r a ∧ four.s.Local p four.q (four.mate r) b ∧
      2 * (0.54622*m + 0.09244*k + δ - four.loss p.val) ≤ a + b := by
  have hm : (4 : ℝ) ≤ m := by exact_mod_cast ht
  have close : JExact (r ^ 2 - 1) m ((m:ℝ)-1) := by
    have c := hd.div_loss hy
    rw [sub_div, div_self hy.val.ne, sub_zero] at c
    change r^2 = X / Y at hr
    rwa [hr]
  have v := VExact.two (p := p.val)
  simp only [ite_eq_left hp] at v
  have bound : 2 * (0.54622*m + 0.09244*k + δ - four.loss p.val) ≤
      (2 + if (m:ℝ) < 5 then 0 else if (m:ℝ) < 6 then 0.999 else
        if (m:ℝ) < 7 then 1.94 else ((m:ℝ)-3)*0.6999) +
      (1 + if (m:ℝ) < 5 then 0.526 else if (m:ℝ) < 6 then 1.053 else
        if (m:ℝ) < 7 then 1.57 else ((m:ℝ)-2)*0.4121) := by
    rw [show four.loss p.val = 1 by simp [loss,s,vd,wild,n,hp]]
    split_ifs with h1 h2 h3
    · norm_cast at h1
      rw [show m = 4 by omega, show k = 0 by omega]
      push_cast
      rcases raise with e|⟨t,_⟩|⟨t,_⟩|⟨t,_⟩ <;> first | omega | linarith
    · norm_cast at h1 h2
      have : (k:ℝ) ≤ 1 := by exact_mod_cast (show k ≤ 1 by omega)
      rw [show m = 5 by omega]
      push_cast
      rcases raise with e|⟨_,e⟩|⟨t,_⟩|⟨t,_⟩ <;> first | omega | linarith
    · norm_cast at h1 h2 h3
      have : (k:ℝ) ≤ 2 := by exact_mod_cast (show k ≤ 2 by omega)
      rw [show m = 6 by omega]
      push_cast
      rcases raise with e|⟨_,e⟩|⟨_,e⟩|⟨t,_⟩ <;> first | omega | linarith
    · have : (k:ℝ) ≤ 3 := by exact_mod_cast hk
      rcases raise with e|⟨_,e⟩|⟨_,e⟩|⟨_,e⟩ <;> linarith
  rcases close.peel_sq_one v (by linarith) (by linarith) with ⟨e,_⟩|⟨e,_⟩
  · refine ⟨_,_,active_short hp hm e,active_long hp hm ?_,bound⟩
    change JExact (-r - ε false) _ _
    simpa [ε, sub_eq_add_neg, add_comm] using e.neg
  · rw [add_comm (2 + _)] at bound
    refine ⟨_,_,active_long hp hm (by simpa [ε] using e),active_short hp hm ?_,bound⟩
    change JExact (-r - ε true) _ _
    simpa [ε, sub_eq_add_neg, add_comm] using e.neg
end OAI.NumberTheory.Beal.Cyclic.Fiber
