import L0Domain
namespace Erdos939.Large0
set_option maxHeartbeats 3000000
set_option maxRecDepth 300000

def cap : Nat := 2^73 - 1
def primorial : Nat := 83294951893662609690425847675448128125490254797437431023480841994855 * 2

def permitted (u : Nat) := Nat.beq (Nat.gcd (u / Nat.gcd u primorial) primorial) 1

def aux (m lim : Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | fuel+1, i, acc =>
    if Nat.ble (Nat.pow i m) lim then aux m lim fuel (Nat.add i 1) (i::acc) else acc

def upto (m lim : Nat) := aux m lim lim 1 []

theorem aux_covers {m lim j : Nat} (fuel i : Nat) (acc : List Nat)
    (h : j ∈ acc ∨ i ≤ j ∧ j < i + fuel ∧ j^m ≤ lim) :
    j ∈ aux m lim fuel i acc := by
  induction fuel generalizing i acc with
  | zero =>
    rw [aux]
    exact h.resolve_right (by omega)
  | succ fuel ih =>
    rw [aux]
    split
    · apply ih
      rw [List.mem_cons]
      change _ ∨ i+1 ≤ j ∧ j < i+1+fuel ∧ j^m ≤ lim
      rcases h with h|h
      · exact .inl (.inr h)
      · by_cases e : j = i
        · exact .inl (.inl e)
        · exact .inr ⟨by omega,by omega,h.2.2⟩
    · rename_i bad
      apply h.resolve_right
      intro v
      exact bad (Nat.ble_eq.mpr (Nat.le_trans (Nat.pow_le_pow_left v.1 _) v.2.2))

theorem upto_covers {m lim j : Nat} (hm : 0 < m) (hj : 0 < j)
    (h : j^m ≤ lim) : j ∈ upto m lim :=
  aux_covers _ _ _ (.inr ⟨hj, by have := Nat.le_trans (Nat.le_self_pow (Nat.ne_of_gt hm) j) h; omega, h⟩)

def grid : List (Nat × Nat) :=
  (upto 7 cap).flatMap fun w => (upto 6 (cap/w^7)).map fun z => (w,z)

def coef (c : Nat) := if Nat.beq (Nat.mod c 16) 0 then c/16 else c

def cell (p : Nat × Nat) : List Nat :=
  let q := p.2 ^ 6 * p.1 ^ 7
  (upto 5 (cap / q)).filterMap fun y =>
    let c := coef (y^5*q)
    if permitted (y*p.2*p.1) && Nat.ble (16*c) cap then some c else none

def fits : List Nat → List (Nat × Nat) → Bool
  | [], _ => true
  | _::_, [] => false
  | c::cs, (d,k)::ds =>
      Nat.beq c d && Nat.ble (2^73) (16*d*(k+1)^4) && fits cs ds

theorem fit_implies {cs : List Nat} {ds : List (Nat × Nat)}
    (ok : fits cs ds = true) {c : Nat} (hc : c ∈ cs) :
    ∃ k, (c,k) ∈ ds ∧ 2^73 ≤ 16*c*(k+1)^4 := by
  induction cs generalizing ds with
  | nil => cases hc
  | cons x xs ih =>
    cases ds with
    | nil => simp [fits] at ok
    | cons y ys =>
      obtain ⟨d,k⟩ := y
      rw [fits,Bool.and_eq_true,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at ok
      rcases List.mem_cons.mp hc with h | h
      · have e := h.trans ok.1.1
        subst d
        exact ⟨k,List.mem_cons_self,ok.1.2⟩
      · obtain ⟨k,hk,b⟩ := ih ok.2 h
        exact ⟨k,List.mem_cons_of_mem _ hk,b⟩

def Represents (ds : List (Nat × Nat)) (cs : List (Nat × Nat)) : Prop :=
   ∀ p ∈ cs, ∀ c ∈ cell p, ∃ k, (c,k) ∈ ds ∧ 2^73 ≤ 16*c*(k+1)^4

def portion (groups : List (List (Nat × Nat))) (i len j n : Nat) :=
   ((((groups.drop i).take len).flatten).drop j).take n

theorem represents_part {groups : List (List (Nat × Nat))} {cs : List (Nat × Nat)}
    (i len j n : Nat) (ok : fits (cs.flatMap cell) (portion groups i len j n) = true) :
    Represents groups.flatten cs := by
  intro p hp c hc
  obtain ⟨k,hk,b⟩ := fit_implies ok (List.mem_flatMap.mpr ⟨p,hp,hc⟩)
  unfold portion at hk
  obtain ⟨v,hv,hv'⟩ := List.mem_flatten.mp (List.mem_of_mem_drop (List.mem_of_mem_take hk))
  exact ⟨k,List.mem_flatten.mpr ⟨v,List.mem_of_mem_drop (List.mem_of_mem_take hv),hv'⟩,b⟩

theorem represents_merge {ds cs : List (Nat × Nat)} {more : List (List (Nat × Nat))}
    (h : Represents ds cs) (h' : Represents ds more.flatten) :
    Represents ds (cs::more).flatten := by
  intro p hp
  rw [List.flatten_cons,List.mem_append] at hp
  exact hp.elim (h p) (h' p)

theorem represents_empty {ds : List (Nat × Nat)} : Represents ds [].flatten := by
  intro p hp
  cases hp
end Erdos939.Large0
