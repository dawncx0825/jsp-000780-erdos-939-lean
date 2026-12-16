import ab.Strip780
namespace Erdos939.Strip

set_option maxHeartbeats 1400000
set_option maxRecDepth 14000

/-- Read one residue table. Every term is checked on all bases modulo m. -/
def test (n m bits : Nat) := Nat.testBit bits (n % m)
def complete (j m bits : Nat) :=
  (List.range m).all fun a => test (a^j) m bits

theorem test_power {j m bits x : Nat} (hm : 0<m) (ok : complete j m bits = true) :
    test (x^j) m bits = true := by
  have h := List.all_eq_true.mp ok (x%m) (List.mem_range.mpr (Nat.mod_lt x hm))
  unfold test at *
  rwa [Nat.pow_mod]

def walk (j n : Nat) : Nat → Nat → Nat → Bool
  | 0, lo, _ => Nat.beq (lo^j) n
  | t+1, lo, hi =>
    let mid := (lo+hi)/2
    if Nat.ble (mid^j) n then walk j n t mid hi else walk j n t lo mid

theorem walk_ok {j x : Nat} (hj : j ≠ 0) (t lo hi : Nat)
    (h1 : lo ≤ x) (h2 : x < hi) (h3 : hi-lo ≤ 2^t) :
    walk j (x^j) t lo hi = true := by
  induction t generalizing lo hi with
  | zero =>
    rw [pow_zero] at h3
    rw [walk,show lo=x by omega]
    exact Nat.beq_eq.mpr rfl
  | succ t ih =>
    rw [pow_succ] at h3
    rw [walk]
    split
    · rename_i hle
      have e := (Nat.pow_le_pow_iff_left hj).mp (Nat.ble_eq.mp hle)
      exact ih _ _ e h2 (by omega)
    · rename_i hlt
      have e : x < (lo+hi)/2 := by
        by_contra! le
        exact hlt (Nat.ble_eq.mpr (Nat.pow_le_pow_left le j))
      exact ih _ _ h1 e (by omega)

theorem walk_power {x j : Nat} (hj : 4≤j) (h : x^j < 2^74) :
    walk j (x^j) 19 0 524288 = true := by
  apply walk_ok (by omega) _ _ _ (by omega) _ (by decide)
  by_contra! le
  have he := (Nat.pow_le_pow_left le 4).trans (Nat.pow_le_pow_right (by omega) hj)
  exact (not_lt.mpr (by decide : 2^74 ≤ 524288^4)) (he.trans_lt h)
def bits4_1040 : Nat := 0x10000000200000000000000010000000000000000000000000000000000000000000200000000000000010002000000000000000100000000000000000002000000000000000100000000000000000000000200000000000000010000000000000000000000000000000000000000000200020000000000010003
private theorem ok4_1040 : complete 4 1040 bits4_1040 = true := by decide +kernel
def bits4_493 : Nat := 0x20100001c800400240000800000042000000108000080440004200010018000800000001800000046000100111008000080000200000010000040010003
private theorem ok4_493 : complete 4 493 bits4_493 = true := by decide +kernel
def hit4 (n : Nat) : Bool :=
  test n 1040 bits4_1040 &&
  test n 493 bits4_493 &&
  walk 4 n 19 0 524288
theorem hit4_ok {x : Nat} (h : x^4 < 2^74) : hit4 (x^4) = true := by
  simp only [hit4, Bool.and_eq_true]
  have t1040 := test_power (x:=x) (by decide) ok4_1040
  have t493 := test_power (x:=x) (by decide) ok4_493
  simp only [t1040, t493, walk_power (by decide) h, and_self]
def bits5_341 : Nat := 0x1000000020000020040000600c0000000000000c0000000c0000000000000c018000080100000100000003
private theorem ok5_341 : complete 5 341 bits5_341 = true := by decide +kernel
def bits5_41 : Nat := 0x1410800420b
private theorem ok5_41 : complete 5 41 bits5_41 = true := by decide +kernel
def bits5_61 : Nat := 0x1005810120206803
private theorem ok5_61 : complete 5 61 bits5_61 = true := by decide +kernel
def hit5 (n : Nat) : Bool :=
  test n 341 bits5_341 &&
  test n 41 bits5_41 &&
  test n 61 bits5_61 &&
  walk 5 n 19 0 524288
theorem hit5_ok {x : Nat} (h : x^5 < 2^74) : hit5 (x^5) = true := by
  simp only [hit5, Bool.and_eq_true]
  have t341 := test_power (x:=x) (by decide) ok5_341
  have t41 := test_power (x:=x) (by decide) ok5_41
  have t61 := test_power (x:=x) (by decide) ok5_61
  simp only [t341, t41, t61, walk_power (by decide) h, and_self]
def bits6_504 : Nat := 0x200000000000000000000000000000000000001010000000000000202000000000000000000000000000000000000010000000000000003
private theorem ok6_504 : complete 6 504 bits6_504 = true := by decide +kernel
def bits6_247 : Nat := 0x8001002000000400000000100000000000000002001000000c004000003
private theorem ok6_247 : complete 6 247 bits6_247 = true := by decide +kernel
def hit6 (n : Nat) : Bool :=
  test n 504 bits6_504 &&
  test n 247 bits6_247 &&
  walk 6 n 19 0 524288
theorem hit6_ok {x : Nat} (h : x^6 < 2^74) : hit6 (x^6) = true := by
  simp only [hit6, Bool.and_eq_true]
  have t504 := test_power (x:=x) (by decide) ok6_504
  have t247 := test_power (x:=x) (by decide) ok6_247
  simp only [t504, t247, walk_power (by decide) h, and_self]
def bits7_1247 : Nat := 0x40000000000000000000030000000000800000000004000000000100000000000000000000021000000000000000000000200000010008000000000000000002003000000080000000000000c0000003000000000000010000000c004000000000000000001000800000040000000000000000000008400000000000000000000080000000002000000000010000000000c000000000000000000003
private theorem ok7_1247 : complete 7 1247 bits7_1247 = true := by decide +kernel
def bits7_71 : Nat := 0x440240400002024023
private theorem ok7_71 : complete 7 71 bits7_71 = true := by decide +kernel
def bits7_113 : Nat := 0x10004800042a20001150800048003
private theorem ok7_113 : complete 7 113 bits7_113 = true := by decide +kernel
def hit7 (n : Nat) : Bool :=
  test n 1247 bits7_1247 &&
  test n 71 bits7_71 &&
  test n 113 bits7_113 &&
  walk 7 n 19 0 524288
theorem hit7_ok {x : Nat} (h : x^7 < 2^74) : hit7 (x^7) = true := by
  simp only [hit7, Bool.and_eq_true]
  have t1247 := test_power (x:=x) (by decide) ok7_1247
  have t71 := test_power (x:=x) (by decide) ok7_71
  have t113 := test_power (x:=x) (by decide) ok7_113
  simp only [t1247, t71, t113, walk_power (by decide) h, and_self]

def hits (u : Nat) : Bool := hit4 u || hit5 u || hit6 u || hit7 u

def possible (n : Nat) : Bool :=
  let g := Nat.gcd n P
  Nat.beq (Nat.mod n (g^4)) 0 && hits (n / Nat.gcd n (g^74))

theorem possible_ok {n : Nat} (hn : 0<n) (h : n<2^74) (hf : Nat.Full 4 n) :
    possible n = true := by
  refine (Bool.and_eq_true ..).mpr ⟨Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd (small hn hf)), ?_⟩
  change hits (rest n) = true
  have lt : rest n < 2^74 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h
  obtain ⟨x,he | he | he | he⟩ := rest_power hn h hf <;> rw [he] at lt ⊢
  · simp [hits,hit4_ok lt]
  · simp [hits,hit5_ok lt]
  · simp [hits,hit6_ok lt]
  · simp [hits,hit7_ok lt]

#print axioms possible_ok
end Erdos939.Strip
