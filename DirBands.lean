module
public import Directional
public import Bands
import OAI.NumberTheory.Beal.Numerics

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.Fiber
open Shape Real
variable {a b c u v n m : ℕ} {R : ℝ}

/-- Parameter 1 is the unrestricted a≤b case. -/
theorem band1 : Band 1 91 (59/10) := by
  refine ⟨by norm_num,by norm_num,by push_cast; beal_num,?_⟩
  intro x y z e l hx hy hz
  norm_num at l
  linarith only [sq_nonneg (7*√z-10*√x),sq_sqrt hx,sq_sqrt hz,l,e,hy]

def DirSlot (R h : ℝ) (m : ℕ) : Prop :=
  26 ≤ m ∧ (1+h)*log 2 + 0.3464*log R < 0.0463*(m*log 2)

def DirTable (n m₄ m₅ m₆ m₇ : ℕ) : Prop :=
  ∃ R : ℝ, ∃ m : ℕ, Band n m R ∧
    DirSlot R 0.493 m₄ ∧ DirSlot R 0.218 m₅ ∧ DirSlot R 0.094 m₆ ∧ DirSlot R 0 m₇

def dirExp (j m₄ m₅ m₆ m₇ : ℕ) : ℕ :=
  if 7 ≤ j then m₇ else if 6 ≤ j then m₆ else if 5 ≤ j then m₅ else m₄

theorem dir_apply {m₄ m₅ m₆ m₇ : ℕ} (g : Global Shape.Local)
    (h : PrimitiveSum a b c) (fa : Full 4 a) (fb : Full 4 b) (fc : Full 4 c)
    (eq : c = a+b) (eu : u^2 = c) (ev : v^2 = a) (even : 2 ∣ b)
    (tab : DirTable n m₄ m₅ m₆ m₇) (le : n*a ≤ b) :
    b < 2^(dirExp (b.factorization 2) m₄ m₅ m₆ m₇) := by
  obtain ⟨R,m,t,s4,s5,s6,s7⟩ := tab
  have hv : 0 < v := Nat.pos_of_ne_zero (fun e => by have := h.a_pos; simp [e] at ev; omega)
  have lt : v < u := by
    by_contra! ho
    have := Nat.pow_le_pow_left ho 2
    have := h.b_pos
    omega
  have co : u.Coprime v := by
    have k := h.ac.symm
    rw [← eu,← ev] at k
    exact Nat.Coprime.of_dvd_left (dvd_pow_self u (by decide : 2 ≠ 0))
      (Nat.Coprime.of_dvd_right (dvd_pow_self v (by decide : 2 ≠ 0)) k)
  have e : b = (u+v)*(u-v) := by
    rw [Nat.mul_sub, Nat.add_mul, Nat.add_mul]
    rw [Nat.mul_comm v u, Nat.add_comm (u*v), Nat.add_sub_add_right, ← sq, ← sq, eu, ev, eq, Nat.add_sub_cancel_left]
  have top : ((u+v:ℕ):ℝ)^2 ≤ R*b := by
    have z := t.top a b c (by exact_mod_cast eq) (by exact_mod_cast le)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    rw [← eu,← ev,Nat.cast_pow,Nat.cast_pow,sqrt_sq (Nat.cast_nonneg _),
      sqrt_sq (Nat.cast_nonneg _),add_comm] at z
    simpa using z
  have bd {m : ℕ} {δ : ℝ} (sl : DirSlot R δ m) (tl : Toll (b.factorization 2) δ) :
      b < 2^m :=
    dir_bits g hv lt co (eu.symm ▸ fc) (ev.symm ▸ fa) fb e even tl
      (zero_lt_one.trans_le t.rl) top sl.1 sl.2
  unfold dirExp
  split_ifs with h7 h6 h5
  · exact bd s7 (.inr (.inr (.inr ⟨h7,le_rfl⟩)))
  · exact bd s6 (.inr (.inr (.inl ⟨h6,le_rfl⟩)))
  · exact bd s5 (.inr (.inl ⟨h5,le_rfl⟩))
  · exact bd s4 (.inl le_rfl)

theorem dirTable1 : DirTable 1 52 46 43 41 := by
  refine ⟨_,_,band1,?_,?_,?_,?_⟩ <;>
    exact ⟨by norm_num, by push_cast; beal_num⟩

theorem dirTable2 : DirTable 2 47 41 38 36 := by
  refine ⟨_,_,band2,?_,?_,?_,?_⟩ <;>
    exact ⟨by norm_num, by push_cast; beal_num⟩

theorem dirTable4 : DirTable 4 43 37 35 33 := by
  refine ⟨_,_,band4,?_,?_,?_,?_⟩ <;>
    exact ⟨by norm_num, by push_cast; beal_num⟩

theorem dirTable8 : DirTable 8 40 34 32 30 := by
  refine ⟨_,_,band8,?_,?_,?_,?_⟩ <;>
    exact ⟨by norm_num, by push_cast; beal_num⟩

theorem dirTable16 : DirTable 16 38 32 29 27 := by
  refine ⟨_,_,band16,?_,?_,?_,?_⟩ <;>
    exact ⟨by norm_num, by push_cast; beal_num⟩

theorem dirTable32 : DirTable 32 37 31 28 26 := by
  refine ⟨_,_,band32,?_,?_,?_,?_⟩ <;>
    exact ⟨by norm_num, by push_cast; beal_num⟩

theorem dirTable64 : DirTable 64 35 29 27 26 := by
  refine ⟨_,_,band64,?_,?_,?_,?_⟩ <;>
    exact ⟨by norm_num, by push_cast; beal_num⟩

theorem dirTable128 : DirTable 128 35 29 26 26 := by
  refine ⟨_,_,band128,?_,?_,?_,?_⟩ <;>
    exact ⟨by norm_num, by push_cast; beal_num⟩

theorem dirTable288 : DirTable 288 34 28 26 26 := by
  refine ⟨_,_,band288,?_,?_,?_,?_⟩ <;>
    exact ⟨by norm_num, by push_cast; beal_num⟩

theorem dirTable1155 : DirTable 1155 33 27 26 26 := by
  refine ⟨_,_,band1155,?_,?_,?_,?_⟩ <;>
    exact ⟨by norm_num, by push_cast; beal_num⟩

#print axioms dir_apply
#print axioms dirTable1
#print axioms dirTable8
end OAI.NumberTheory.Beal.Cyclic.Fiber
