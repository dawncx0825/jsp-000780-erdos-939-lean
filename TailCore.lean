import Sparse

namespace Erdos939.Large1

/-- Every odd t with 3·2^72 < t^4 < 2^74 is covered by the progression
    345001+2i, 0 ≤ i < 16384. -/
def runTail (k : Nat) (qs : List Tile) (x : Nat) :=
  probe 2 k x 345001 14 0 (collect x 345001 qs ((1 <<< 16384)-1))

def TailPass (k : Nat) (xs : List Nat) :=
  ∀ x ∈ xs, ∀ t v : Nat, t%2=1 → 3*2^72<t^4 → t^4<2^74 →
    t^4=x+k*v^4 → x.Coprime (t^4) → x<k*v^4 → False

theorem tailPass {qs : List Tile} {k : Nat} {parts : List (List Nat)} (hk : 0<k)
    (ok : qs.all (valid 2 k 16384) = true)
    (hits : ∀ l ∈ parts, l.all (runTail k qs) = true) : TailPass k parts.flatten := by
  intro x hx t v odd lo high eq co ord
  obtain ⟨l,hl,mem⟩ := List.mem_flatten.mp hx
  have h := List.all_eq_true.mp (hits l hl) x mem
  have a : 345000<t := (Nat.pow_lt_pow_iff_left (by decide : 4 ≠ 0)).mp
    (Nat.lt_of_le_of_lt (by decide : 345000^4≤3*2^72) lo)
  have b : t<370728 := (Nat.pow_lt_pow_iff_left (by decide : 4 ≠ 0)).mp
    (Nat.lt_of_lt_of_le high (by decide : 2^74≤370728^4))
  let i := (t-345001)/2
  have he : 345001+2*i=t := by unfold i; omega
  have hi : i<16384 := by unfold i; omega
  have ha : ((1 <<< 16384)-1 : Nat).testBit i = true := by
    rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hi
  have e : (345001+2*i)^4=t^4 := congrArg (·^4) he
  have live := collect_hit ok hi (e.trans eq) (by rwa [e]) ha
  have good := probe_ok (l:=14) hi live h
  rw [zero_add,he,reject_eq hk eq co ord high] at good
  exact Bool.false_ne_true good

#print axioms tailPass
end Erdos939.Large1
