import Generate780
namespace Erdos939.C62

def upto (e maxN : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, i =>
    if Nat.ble (i^e) maxN then i :: upto e maxN fuel (i+2) else []

def roots (e maxN : Nat) := upto e maxN maxN 1

theorem mem_roots {e m j : Nat} (he : 0 < e) (hj : j%2=1) (hl : j^e ≤ m) :
    j ∈ roots e m := by
  suffices ∀ fuel i, i%2=1 → i ≤ j → j < i+fuel → j ∈ upto e m fuel i by
    have hjm := (Nat.le_self_pow he.ne' j).trans hl
    exact this m 1 (by decide) (by omega) (by omega)
  intro fuel
  induction fuel with
  | zero => intro i _ h g; omega
  | succ fuel ih =>
    intro i hi lt gt
    have h := (Nat.pow_le_pow_left lt e).trans hl
    rw [upto, ite_eq_left (Nat.ble_eq.mpr h)]
    by_cases hj' : j=i
    · exact List.mem_cons.mpr (.inl hj')
    · exact List.mem_cons.mpr (.inr (ih _ (by omega) (by omega) (by omega)))

def sq (n : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | fuel+1, i =>
    if Nat.ble (i*i) n then
      if Nat.beq (Nat.mod n (i*i)) 0 then false else sq n fuel (i+2)
    else true

theorem sq_ok {n : Nat} (h : Squarefree n) (fuel i : Nat) (h2 : 2 ≤ i) :
    sq n fuel i = true := by
  induction fuel generalizing i with
  | zero => rfl
  | succ fuel ih =>
    have e : Nat.beq (Nat.mod n (i*i)) 0 ≠ true := by
      intro eq
      have := Nat.isUnit_iff.mp (h i (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp eq)))
      omega
    rw [sq]
    split
    · exact ih _ (by omega)
    · rfl

def coeff (m : Nat) : List Nat :=
  (roots 7 m).flatMap fun w =>
  (roots 6 (m / w^7)).flatMap fun z =>
  ((roots 5 (m / (z^6*w^7))).filter fun y => sq (y*z*w) (y*z*w) 3).map
    fun y => y^5 * (z^6*w^7)

def coeffs (r : Nat) := (coeff (2^62-1)).filter fun d => Nat.beq (Nat.mod d 16) r
def expand (d : Nat) := (roots 4 ((2^62-1)/d)).map fun x => x^4*d

theorem fourth_one {x : Nat} (h : x%2=1) : x^4%16=1 := by
  have t : ∀ a : Fin 16, a.val%2=1 → a.val^4%16=1 := by decide
  rw [Nat.pow_mod]
  exact t ⟨x%16, by omega⟩ (by simp; omega)

theorem odd_shape {a : Nat} (o : a%2=1) (bound : a < 2^62) (f : Nat.Full 4 a) :
    a ∈ (coeffs (a%16)).flatMap expand := by
  obtain ⟨x,y,z,w,hx,hy,hz,hw,hs,he⟩ := full4_decompose (by omega : 0<a) f
  have all : x%2=1 ∧ y%2=1 ∧ z%2=1 ∧ w%2=1 := by
    rw [he] at o
    have hm {u v : Nat} (h : (u*v)%2=1) : u%2=1 ∧ v%2=1 := by
      rw [Nat.mul_mod] at h
      have a : u%2=0 ∨ u%2=1 := by omega
      have b : v%2=0 ∨ v%2=1 := by omega
      rcases a with a|a <;> rcases b with b|b <;> first | exact ⟨a,b⟩ | simp [a,b] at h
    have po {u k : Nat} (k0 : k ≠ 0) (h : u^k%2=1) : u%2=1 := by
      rw [Nat.pow_mod] at h
      by_contra hh
      rw [show u%2=0 by omega, zero_pow k0] at h
      contradiction
    have p := hm o
    have q := hm p.2
    have t := hm q.2
    exact ⟨po (by decide) p.1,po (by decide) q.1,po (by decide) t.1,po (by decide) t.2⟩
  obtain ⟨ox,oy,oz,ow⟩ := all
  have hb : x^4 * (y^5 * (z^6*w^7)) ≤ 2^62-1 := by omega
  have h1 := (Nat.le_mul_of_pos_left _ (by positivity : 0 < x^4)).trans hb
  have h2 := (Nat.le_mul_of_pos_left _ (by positivity : 0 < y^5)).trans h1
  have h3 := (Nat.le_mul_of_pos_left _ (by positivity : 0 < z^6)).trans h2
  have hd : y^5 * (z^6*w^7) ∈ coeff (2^62-1) :=
    List.mem_flatMap.mpr ⟨w,mem_roots (by decide) ow h3,List.mem_flatMap.mpr
      ⟨z,mem_roots (by decide) oz ((Nat.le_div_iff_mul_le (by positivity)).mpr h2),
       List.mem_map.mpr ⟨y,List.mem_filter.mpr
         ⟨mem_roots (by decide) oy ((Nat.le_div_iff_mul_le (by positivity)).mpr h1),
          sq_ok hs _ _ (by decide)⟩,rfl⟩⟩⟩
  have hr : (y^5 * (z^6*w^7))%16 = a%16 := by
    rw [he,Nat.mul_mod (x^4),fourth_one ox,one_mul,Nat.mod_mod]
  exact List.mem_flatMap.mpr ⟨_,List.mem_filter.mpr ⟨hd,Nat.beq_eq.mpr hr⟩,
    List.mem_map.mpr ⟨x,mem_roots (by decide) ox
      ((Nat.le_div_iff_mul_le (by positivity)).mpr hb),he.symm⟩⟩
end Erdos939.C62
