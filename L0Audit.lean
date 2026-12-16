import L0Fetch
namespace Erdos939.Large0
set_option maxHeartbeats 1000000

/-- The integer argument is d = e/16. -/
def stream (b m c i : Nat) : Nat → Bool
| 0 => true
| n+1 => fetch b (Nat.mod (Nat.mul c (Nat.pow (Nat.add i n) 4)) m) && stream b m c i n

theorem stream_hit {b m c i n x : Nat} (h : stream b m c i n = true)
    (hl : i ≤ x) (hu : x < i + n) : b.testBit (c*x^4%m) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [stream,Bool.and_eq_true] at h
    by_cases e : x = i + n
    · subst x
      exact (fetch_correct _ _).symm.trans h.1
    · exact ih h.2 (by omega)

def pass (b m : Nat) : List (Nat × Nat) → Bool
| [] => true
| (c,n)::xs => stream b m c 1 n && pass b m xs

def Safe (b m : Nat) (xs : List (Nat × Nat)) : Prop :=
  ∀ f ∈ xs, ∀ x : Nat, 0 < x → x ≤ f.2 → b.testBit (f.1*x^4%m) = true

theorem pass_safe {b m : Nat} {xs : List (Nat × Nat)} (h : pass b m xs = true) :
    Safe b m xs := by
  induction xs with
  | nil => intro f hf;cases hf
  | cons q qs ih =>
    obtain ⟨c,n⟩ := q
    rw [pass,Bool.and_eq_true] at h
    intro f hf x hx hy
    rcases List.mem_cons.mp hf with e|h'
    · subst f
      change x ≤ n at hy
      exact stream_hit h.1 hx (by omega)
    · exact ih h.2 f h' x hx hy

theorem pass_single {b m c n : Nat} (h : stream b m c 1 n = true) :
    Safe b m [(c,n)] := pass_safe (by simp [pass,h])

theorem concat {b m c n t : Nat} (x : stream b m c 1 n = true)
    (y : stream b m c (n+1) t = true) : stream b m c 1 (n+t) = true := by
  induction t with
  | zero => exact x
  | succ t ih =>
    rw [stream,Bool.and_eq_true] at y
    rw [Nat.add_succ,stream,Bool.and_eq_true]
    exact ⟨by simpa only [show Nat.add 1 (n+t)=Nat.add (n+1) t by change 1+(n+t)=(n+1)+t;omega] using y.1, ih y.2⟩

theorem merge {b m : Nat} {xs : List (Nat × Nat)} {ys : List (List (Nat × Nat))}
    (h : Safe b m xs) (k : Safe b m ys.flatten) : Safe b m (xs::ys).flatten := by
  intro f hf
  rw [List.flatten_cons,List.mem_append] at hf
  exact hf.elim (h f) (k f)

theorem empty {b m : Nat} : Safe b m [].flatten := by intro f h; cases h

theorem done {b m : Nat} {ys : List (List (Nat × Nat))}
    (h : ∀ y ∈ ys, Safe b m y) : Safe b m ys.flatten := by
  intro f hf
  obtain ⟨y,h1,h2⟩ := List.mem_flatten.mp hf
  exact h y h1 f h2
end Erdos939.Large0
