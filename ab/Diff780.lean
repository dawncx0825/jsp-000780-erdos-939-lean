import Mathlib.Data.Nat.GCD.Basic

/-!
Bit-parallel difference test. The shrinking fold discards the upper half after
each OR. A bit at any y-offset survives at its common final residue. No
injectivity or probabilistic assumption is needed.
-/
namespace Erdos939.Diff
set_option maxHeartbeats 1000000

def shrink (j : Nat) : Nat → Nat → Nat
  | 0, v => v
  | k+1, v =>
    let h := (2^k)*j
    shrink j k ((v % (1 <<< h)) ||| (v >>> h))

theorem shrink_live {i j k z v : Nat} (hi : i < j) (hz : z < 2^k)
    (h : v.testBit (i+z*j) = true) : (shrink j k v).testBit i = true := by
  induction k generalizing z v with
  | zero =>
    have : z = 0 := by simpa using hz
    simpa [shrink,this] using h
  | succ k ih =>
    rw [shrink]
    by_cases h1 : z < 2^k
    · apply ih h1
      have hle := Nat.mul_le_mul_right j (show z + 1 ≤ 2^k by omega)
      rw [Nat.add_mul,one_mul] at hle
      have hlt : i+z*j < 2^k*j := by omega
      rw [Nat.testBit_or,Bool.or_eq_true]
      exact .inl (by simp [Nat.shiftLeft_eq,Nat.testBit_mod_two_pow,hlt,h])
    · rw [Nat.pow_succ] at hz
      apply ih (z:=z-2^k) (by omega)
      rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight]
      right
      rw [Nat.sub_mul]
      have hle := Nat.mul_le_mul_right j (show 2^k ≤ z by omega)
      rwa [show 2^k*j+(i+(z*j-2^k*j))=i+z*j by omega]

structure Mask where
  width : Nat
  level : Nat
  columns : Nat
  values : Nat

def project (j x : Nat) (r : Mask) :=
  let m := r.width
  let v := Nat.lor r.values (Nat.shiftLeft r.values m)
  let s := Nat.sub m (Nat.mod x m)
  shrink j r.level (Nat.land r.columns (Nat.shiftRight v s))

def valid (j : Nat) (r : Mask) : Bool :=
  0 < r.width && r.width%j == 0 && r.width ≤ 2^r.level*j

def containsY (y : Nat) (r : Mask) : Bool := r.columns.testBit (y%r.width)
def containsE (e : Nat) (r : Mask) : Bool := r.values.testBit (e%r.width)

theorem project_live {j x y e : Nat} {r : Mask} (hj : 0 < j) (ok : valid j r = true)
    (eq : y = x+e) (hy : containsY y r = true) (he : containsE e r = true) :
    (project j x r).testBit (y%j) = true := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨hm,hd⟩,hk⟩ := ok
  let m := r.width
  let s := m - x%m
  have ha := Nat.mod_lt x hm
  have hb := Nat.mod_lt y hm
  have hc := Nat.mod_lt e hm
  have hde := Nat.dvd_of_mod_eq_zero hd
  have hz : (y%m)/j < 2^r.level :=
    (Nat.div_lt_iff_lt_mul hj).mpr (Nat.lt_of_lt_of_le hb hk)
  apply shrink_live (Nat.mod_lt y hj) hz
  rw [← Nat.mod_mod_of_dvd y hde,Nat.mul_comm ((y%m)/j), Nat.mod_add_div]
  change (r.columns &&& ((r.values ||| (r.values <<< m)) >>> s)).testBit (y%m) = true
  rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight,Nat.testBit_or,Bool.or_eq_true]
  refine ⟨hy,?_⟩
  have a : y%m=(x%m+e%m)%m := by rw [eq,Nat.add_mod]
  have xx : x%m<m := ha
  have ee : e%m<m := hc
  by_cases lo : x%m+e%m<m
  · rw [Nat.mod_eq_of_lt lo] at a
    have l : s+y%m=m+e%m := by unfold s;omega
    right
    rw [l,Nat.testBit_shiftLeft]
    simpa using (show r.values.testBit (e%m)=true from he)
  · rw [Nat.mod_eq_sub_mod (show m ≤ x%m+e%m by omega),Nat.mod_eq_of_lt (show x%m+e%m-m<m by omega)] at a
    have l : s+y%m=e%m := by unfold s;omega
    exact .inl (by rw [l]; exact he)

def gather (j x : Nat) : List Mask → Nat → Nat
  | [], v => v
  | r::rs, v =>
    if v == 0 then 0 else gather j x rs (v &&& project j x r)

theorem gather_live {j x y e : Nat} {rs : List Mask} {v : Nat}
    (hj : 0 < j) (ok : rs.all (valid j) = true)
    (eq : y=x+e) (hy : rs.all (containsY y) = true) (he : rs.all (containsE e) = true)
    (hv : v.testBit (y%j) = true) : (gather j x rs v).testBit (y%j) = true := by
  induction rs generalizing v with
  | nil => exact hv
  | cons r rs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok hy he
    rw [gather]
    split
    · rename_i hz
      simp [beq_iff_eq.mp hz] at hv
    · exact ih ok.2 hy.2 he.2 (by simp [hv,project_live hj ok.1 eq hy.1 he.1])

def sig (j x : Nat) (rs : List Mask) :=
  gather j (x/16) rs ((1 <<< j)-1)

theorem sig_live {j x y e : Nat} {rs : List Mask}
    (hj : 0 < j) (ok : rs.all (valid j) = true)
    (eq : y=x+e) (h16 : 16 ∣ e)
    (hy : rs.all (containsY (y/16)) = true) (he : rs.all (containsE (e/16)) = true) :
    (sig j x rs).testBit ((y/16)%j) = true := by
  have eq' : y/16=x/16+e/16 := by omega
  apply gather_live hj ok eq' hy he
  have hi := Nat.mod_lt (y/16) hj
  simp [Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,hi]

#print axioms sig_live
end Erdos939.Diff
