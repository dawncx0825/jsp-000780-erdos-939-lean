import Split780

namespace Erdos939.Pure

def roots (b : ℕ) := ((enumerate4 (16*b)).filter fun t => t%16 == 0).map (·/16)

theorem mem_roots {u b : ℕ} (hu : 0 < u) (h : Good u) (hb : u < b) : u ∈ roots b := by
  have hm := mem_enumerate4 (by positivity : 0 < 16*u)
    (show 16*u < 16*b by omega) (good_times16 h)
  exact List.mem_map.mpr ⟨16*u,List.mem_filter.mpr ⟨hm, by simp⟩,by simp⟩

def odds := (enumerate4 (2^38)).filter fun t => t%2 == 1

theorem mem_odds {q : ℕ} (hq : 0 < q) (h : Good q)
    (h4 : ¬ 4 ∣ q) (hb : q < 2^38) : oddQ q ∈ odds := by
  have ho : 0 < oddQ q ∧ oddQ q < 2^38 ∧ oddQ q % 2 = 1 := by
    unfold oddQ
    split <;> omega
  exact List.mem_filter.mpr ⟨mem_enumerate4 ho.1 ho.2.1 (full_oddQ h h4),beq_iff_eq.mpr ho.2.2⟩

def mask (m : ℕ) : List ℕ → ℕ
  | [] => 0
  | t :: ts => (1 <<< (t%m)) ||| mask m ts

theorem hit {u : ℕ} {us : List ℕ} (m : ℕ) (hu : u ∈ us) :
    (mask m us).testBit (u % m) = true := by
  induction us with
  | nil => simp at hu
  | cons x xs ih =>
    rcases List.mem_cons.mp hu with h | h
    · subst x
      simp [mask, Nat.testBit_shiftLeft]
    · simp [mask, ih h]

def mayHit (n : ℕ) : Bool :=
  (mask 4093 odds).testBit (n%4093) &&
  (mask 8191 odds).testBit (n%8191) &&
  (mask 16381 odds).testBit (n%16381) &&
  odds.contains n

theorem mayHit_of_mem {n : ℕ} (h : n ∈ odds) : mayHit n = true := by
  simp [mayHit,hit 4093 h,hit 8191 h,hit 16381 h,h]

def pass (u v : ℕ) : Bool :=
  let x := (v+u)/2
  let y := (v-u)/2
  !(u < v && v+u ≤ 2*370727 && (v+u)%2 == 0 &&
    x.gcd y == 1 && mayHit (oddQ (x^2+y^2)))

def check : Bool :=
  (roots 370728).all fun u => (roots 741455).all fun v => pass u v

theorem excluded (ok : check = true) {x y a : ℕ} (hxy : y < x) (hy : 0 < y) (ha : 0 < a)
    (e : a + y^4 = x^4) (co : x.Coprime y) (hf : Nat.Full 4 a)
    (bound : x^4 < 2^74) : False := by
  have hx : x < 370728 :=
    (Nat.pow_lt_pow_iff_left (by decide : 4 ≠ 0)).mp (bound.trans_le (by decide))
  obtain ⟨hu,hv,hq⟩ := factors hxy ha e co hf
  have hux := mem_roots (by omega) hu (show x-y < 370728 by omega)
  have hvx := mem_roots (by omega) hv (show x+y < 741455 by omega)
  have hq' : x^2 + y^2 < 2^38 := by
    have h1 := Nat.pow_le_pow_left (show x ≤ 370727 by omega) 2
    have h2 := Nat.pow_le_pow_left (show y ≤ 370727 by omega) 2
    omega
  have ht := mayHit_of_mem (mem_odds (by positivity) hq (q_odd co) hq')
  have hp := List.all_eq_true.mp (List.all_eq_true.mp ok _ hux) _ hvx
  simp [pass,show x-y < x+y by omega, show x+y+(x-y) ≤ 2*370727 by omega,
    show (x+y+(x-y)) % 2 = 0 by omega, show (x+y+(x-y))/2=x by omega,
    show (x+y-(x-y))/2=y by omega, co.gcd_eq_one,ht] at hp

end Erdos939.Pure
