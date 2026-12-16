module
public import Weighted
public import OAI.NumberTheory.Beal.Cyclic.Shape
import OAI.NumberTheory.Beal.Numerics
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.Fiber
open Shape Real
open scoped Classical

private theorem inv_jet {p : Nat.Primes} {x : PadicAlgCl p.val} {m : ℝ} {b : Bool}
    (h : JBound (x - ε b) m (m-1)) (hm : 0 < m) :
    JBound (x⁻¹ - ε b) m (m-1) := by
  have he : JExact (ε b : PadicAlgCl p.val) 0 0 := by
    cases b
    · exact JExact.one.neg
    · exact JExact.one
  have hx := he.add_of_lt h hm
  rw [add_sub_cancel] at hx
  have hx' : JExact x 0 (0-1) := hx.mono (le_min (by norm_num) (by linarith))
  have t := h.div_loss hx'
  rw [sub_zero] at t
  have n := hx'.val.ne
  cases b
  · rw [show x⁻¹ - ε false = (x - ε false)/x by simp [ε]; field_simp; ring]
    exact t
  · rw [show x⁻¹ - ε true = -((x - ε true)/x) by simp [ε]; field_simp; ring]
    exact t.neg

theorem inv_local {p : Nat.Primes} {x : PadicAlgCl p.val} {g : ℝ}
    (h : square.Local p four.q x g) : square.Local p four.q x⁻¹ g := by
  cases h with
  | inactive h hd hg =>
    exact .inactive h.inv_loss hd (by simpa using hg)
  | active b c d h hm hc hd h0 h1 hg =>
    have hw : 0 ≤ square.wild p.val := by unfold wild; split <;> norm_num
    simp only [vd] at hm
    exact .active b c d (inv_jet h (by linarith)) hm hc hd h0 h1 hg
  | light b h hm hg =>
    have hw : 0 ≤ square.wild p.val := by unfold wild; split <;> norm_num
    simp only [vd] at hm
    exact .light b (inv_jet h (by linarith)) hm hg

theorem pair_stable {u v : ℕ} {w : Qbar} (hw : square.Root w) :
    inverseStable w {w*u/v, (v:Qbar)/(-(w*u))} := by
  let r := w*u/v
  have rev : (v:Qbar)/(-(w*u)) = (-r)⁻¹ := by simp [r,inv_div,div_neg]
  rw [rev]
  change inverseStable w {r, (-r)⁻¹}
  intro x hx σ
  have keep (e : σ w = w) : σ r = r := by simp [r,e]
  have swap (e : σ w ≠ w) : σ r = -r := by
    have t := (hw.cases (hw.map σ)).resolve_left e
    simp [Shape.e] at t
    simp [r,t,neg_div]
  rcases Finset.mem_insert.mp hx with rfl|hx
  · constructor
    · intro e; simp [keep e]
    · intro e; simp only [swap e,Finset.mem_insert,Finset.mem_singleton]; exact .inr trivial
  · obtain rfl := Finset.mem_singleton.mp hx
    constructor
    · intro e; simp [keep e]
    · intro e; simp [swap e]

theorem pair_avoid {u v : ℕ} {w : Qbar} (hw : square.Root w)
    (hu : 0 < u) (hv : 0 < v) :
    ∀ t ∈ ({w*u/v,(v:Qbar)/(-(w*u))} : Finset Qbar), t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1 := by
  have hn : (w*u:Qbar) ≠ 0 := mul_ne_zero hw.ne_zero (by exact_mod_cast hu.ne')
  have vn : (v:Qbar) ≠ 0 := by exact_mod_cast hv.ne'
  have hw' : w^2 = -1 := by
    simp [Root,Shape.e] at hw
    linear_combination hw
  have ne : (w*u)^2 ≠ (v:Qbar)^2 := by
    rw [mul_pow,hw',neg_one_mul]
    intro e
    have k : (u:Qbar)^2+v^2 = 0 := by rw [← e]; ring
    have j : u^2+v^2 = 0 := by exact_mod_cast k
    have : 0 < u^2 + v^2 := by positivity
    omega
  intro t ht
  simp only [Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl
  · refine ⟨div_ne_zero hn vn,?_,?_⟩
    · intro e; apply ne; rw [(div_eq_one_iff_eq vn).mp e]
    · intro e; apply ne; rw [(div_eq_iff vn).mp e]; ring
  · refine ⟨div_ne_zero vn (neg_ne_zero.mpr hn),?_,?_⟩
    · intro e; apply ne; rw [(div_eq_one_iff_eq (neg_ne_zero.mpr hn)).mp e]; ring
    · intro e; apply ne; rw [(div_eq_iff (neg_ne_zero.mpr hn)).mp e]; ring

end OAI.NumberTheory.Beal.Cyclic.Fiber
