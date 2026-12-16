import Search
namespace Erdos939.Large1

set_option maxHeartbeats 900000

def probe (R k x z : Nat) : Nat → Nat → Nat → Bool
  | 0, b, mask => Nat.beq mask 0 || reject k x (z+R*b)
  | l+1, b, mask =>
    Nat.beq mask 0 ||
      (probe R k x z l b (Nat.mod mask (1 <<< (2^l))) &&
       probe R k x z l (b+2^l) (Nat.shiftRight mask (2^l)))

theorem probe_ok {R k x z b mask i l : Nat}
    (hi : i<2^l) (bit : mask.testBit i = true)
    (ok : probe R k x z l b mask = true) : reject k x (z+R*(b+i)) = true := by
  induction l generalizing b mask i with
  | zero =>
    have e : i=0 := by simpa using hi
    rw [probe, Bool.or_eq_true] at ok
    rcases ok with h|h
    · simp [Nat.beq_eq.mp h] at bit
    · simpa [e] using h
  | succ l ih =>
    rw [probe,Bool.or_eq_true] at ok
    rcases ok with h|h
    · simp [Nat.beq_eq.mp h] at bit
    obtain ⟨low,high⟩ := (Bool.and_eq_true ..).mp h
    by_cases e : i<2^l
    · refine ih e ?_ low
      change (mask%(1 <<< 2^l)).testBit i = true
      simp [Nat.shiftLeft_eq,Nat.testBit_mod_two_pow,e,bit]
    · rw [pow_succ] at hi
      have ht : (Nat.shiftRight mask (2^l)).testBit (i-2^l)=true := by
        change (mask >>> 2^l).testBit (i-2^l) = true
        rw [Nat.testBit_shiftRight,Nat.add_sub_of_le (by omega)]
        exact bit
      have a := ih (by omega) ht high
      rwa [show b+2^l+(i-2^l)=b+i by omega] at a

structure Index where
  b : Nat
  data : Nat

def roots (u : Index) (r : Nat) : List Nat :=
  let top := Nat.shiftRight u.data (Nat.mul (Nat.div r 16) (Nat.mul 4 u.b))
  let m := Nat.shiftLeft 1 u.b
  [Nat.mod top m, Nat.mod (Nat.shiftRight top u.b) m,
   Nat.mod (Nat.shiftRight top (2*u.b)) m, Nat.mod (Nat.shiftRight top (3*u.b)) m]

def indexOK (k : Nat) (u : Index) : Bool :=
  (List.range (64*k)).all fun z =>
    let a := z^4%(256*k)
    z%2==0 || ((roots u a).contains z && (roots u ((a+256*k-16*k)%(256*k))).contains z)

theorem roots_of_offsets {z k r : Nat} {u : Index}
    (_hk : 0<k) (hr : r<256*k) (o : z%2=1)
    (ok : indexOK k u = true) (mem : z ∈ offsets k r) : z ∈ roots u r := by
  obtain ⟨hz,h⟩ := List.mem_filter.mp mem
  have v := List.all_eq_true.mp ok z hz
  simp only [o, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at v h
  have hh := v.resolve_left (by decide)
  rcases h with h|h
  · exact h ▸ hh.1
  · have e : (z^4%(256*k)+256*k-16*k)%(256*k) = r := by
      rw [h]
      by_cases lt : r+16*k<256*k
      · rw [Nat.mod_eq_of_lt lt,show r+16*k+256*k-16*k=r+256*k by omega,
          Nat.add_mod_right,Nat.mod_eq_of_lt hr]
      · rw [Nat.mod_eq_sub_mod (show 256*k≤r+16*k by omega),
            Nat.mod_eq_of_lt (show r+16*k-256*k<256*k by omega),
            show r+16*k-256*k+256*k-16*k=r by omega,Nat.mod_eq_of_lt hr]
    exact e ▸ hh.2

def fast (k l : Nat) (u : Index) (qs : List Tile) (x : Nat) : Bool :=
  (roots u (x%(256*k))).all fun z =>
    probe (64*k) k x z l 0 (collect x z qs ((1 <<< (2^l))-1))

theorem fast_sound {k l x t v : Nat} {u : Index} {qs : List Tile}
    (hk : 0<k) (lt : k<16) (ot : t%2=1)
    (validU : indexOK k u = true) (ok : qs.all (valid (64*k) k (2^l)) = true)
    (covered : t<64*k*2^l) (checked : fast k l u qs x = true)
    (eq : t^4=x+k*v^4) (ev : 16 ∣ k*v^4) (co : x.Coprime (t^4))
    (ord : x<k*v^4) (b : t^4<2^74) : False := by
  let z := t%(64*k)
  let i := t/(64*k)
  have odd : z%2=1 := by
    rw [show z=t%(64*k) from rfl,Nat.mod_mod_of_dvd _ (show 2 ∣ 64*k by omega)]
    exact ot
  have hm := roots_of_offsets hk (Nat.mod_lt x (by omega)) odd validU (offset_hit hk lt eq ev)
  have h := List.all_eq_true.mp checked _ hm
  have hi : i < 2^l := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rwa [mul_comm (2^l)])
  have ha : ((1 <<< (2^l))-1 : Nat).testBit i = true := by
    simp [Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,hi]
  have e : (z+64*k*i)^4=t^4 := congrArg (·^4) (Nat.mod_add_div _ _)
  have live := collect_hit ok hi (e.trans eq) (by rwa [e]) ha
  have good := probe_ok hi live h
  rw [zero_add,reject_eq hk (e.trans eq) (by rwa [e]) ord (by rwa [e])] at good
  contradiction

#print axioms fast_sound
end Erdos939.Large1
