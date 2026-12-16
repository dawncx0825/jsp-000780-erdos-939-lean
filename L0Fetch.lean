import Init
namespace Erdos939.Large0
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 70000
def fragment (z n : Nat) := Nat.land (Nat.sub (Nat.shiftLeft 1 65536) 1) (Nat.shiftRight z (Nat.shiftLeft n 16))
def block (z : Nat) : Nat → Nat
| 0 => fragment z 0
| n+1 => fragment z n.succ
def fetch (z i : Nat) : Bool :=
  Nat.beq (Nat.land 1 (Nat.shiftRight (block z (Nat.shiftRight i 16)) (Nat.land 65535 i))) 1
theorem fetch_correct (z i : Nat) : fetch z i = z.testBit i := by
  have h : ∀ k, block z k = fragment z k := by intro k;cases k <;> rfl
  have e : 65535 &&& i = i%65536 := by
    rw [Nat.and_comm,show 65535 = 2^16-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
  have hb : i%65536 < 65536 := Nat.mod_lt _ (by decide)
  have he : (block z (i >>> 16)).testBit (65535 &&& i) = z.testBit i := by
    rw [h,e]
    change ((1 <<< 65536)-1 &&& (z >>> ((i >>> 16) <<< 16))).testBit (i%65536) = _
    rw [Nat.testBit_and,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one,Nat.testBit_shiftRight]
    rw [Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,Nat.mul_comm]
    simp only [hb,decide_true,Bool.true_and]
    change z.testBit (65536*(i / 65536)+i%65536) = _
    rw [Nat.div_add_mod]
  rw [← he]
  let w := block z (i >>> 16) >>> (65535 &&& i)
  change Nat.beq (1 &&& w) 1 = (1 &&& w != 0)
  have hw : 1 &&& w = w%2 := by
    rw [Nat.and_comm,show 1=2^1-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
  rw [hw]
  rcases Nat.mod_two_eq_zero_or_one w with a|a <;> rw [a] <;> rfl
end Erdos939.Large0
