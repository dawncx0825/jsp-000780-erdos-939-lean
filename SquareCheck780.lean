import SquareShape780

namespace Erdos939.SquarePair

def covers (m mask : ℕ) : Bool :=
  (List.range m).all fun i => mask.testBit (i^2 % m)

theorem covered {m mask : ℕ} (pos : 0 < m) (h : covers m mask = true) (x : ℕ) :
    mask.testBit (x^2 % m) = true := by
  rw [Nat.pow_mod]
  exact List.all_eq_true.mp h _ (List.mem_range.mpr (Nat.mod_lt x pos))

def sq8 : ℕ := 19
theorem cov8 : covers 8 sq8 = true := by decide +kernel
def sq315 : ℕ := 2090063565714840975507439857922816666769869446553589086373611783807712085642474615483150696979
theorem cov315 : covers 315 sq315 = true := by decide +kernel
def sq143 : ℕ := 12337925766874303876000583143494390993435
theorem cov143 : covers 143 sq143 = true := by decide +kernel
def sq323 : ℕ := 4341437005659545356311106875435249476073376895144305954155417450284306736590537326127758294319635
theorem cov323 : covers 323 sq323 = true := by decide +kernel
def sq667 : ℕ := 23921134615710081803813205065126949014494889956005559412592256605230168427806651291098833792239843776328286105791500976159449908853562896422428708725352164064531271593724336268645919248941339358863955
theorem cov667 : covers 667 sq667 = true := by decide +kernel
def sq1147 : ℕ := 240355483904209556250117814217988047853750090996989245239213756864721840918091756156358578476895540629567895600371917725012011914877156072965119863964107061083975624641898967745958324491973784849172320774103970469743703673577470536478499541608894153796970941488230661536224972592482038551044692071406062434779828958411136036620800636586916120211
theorem cov1147 : covers 1147 sq1147 = true := by decide +kernel
def sq41 : ℕ := 1870503675703
theorem cov41 : covers 41 sq41 = true := by decide +kernel
def sq43 : ℕ := 3678700564051
theorem cov43 : covers 43 sq43 = true := by decide +kernel
def sq47 : ℕ := 4626135339999
theorem cov47 : covers 47 sq47 = true := by decide +kernel
def sq53 : ℕ := 5310023542746835
theorem cov53 : covers 53 sq53 = true := by decide +kernel
def sq59 : ℕ := 156326468341437115
theorem cov59 : covers 59 sq59 = true := by decide +kernel
def sq61 : ℕ := 1662926210933060155
theorem cov61 : covers 61 sq61 = true := by decide +kernel

def squarePossible (t : ℕ) : Bool :=
  sq8.testBit (t%8) &&
  sq315.testBit (t%315) &&
  sq143.testBit (t%143) &&
  sq323.testBit (t%323) &&
  sq667.testBit (t%667) &&
  sq1147.testBit (t%1147) &&
  sq41.testBit (t%41) &&
  sq43.testBit (t%43) &&
  sq47.testBit (t%47) &&
  sq53.testBit (t%53) &&
  sq59.testBit (t%59) &&
  sq61.testBit (t%61)

theorem keep_square (x : ℕ) : squarePossible (x^2) = true := by
  simp only [squarePossible,
    covered (by decide) cov8 x,
    covered (by decide) cov315 x,
    covered (by decide) cov143 x,
    covered (by decide) cov323 x,
    covered (by decide) cov667 x,
    covered (by decide) cov1147 x,
    covered (by decide) cov41 x,
    covered (by decide) cov43 x,
    covered (by decide) cov47 x,
    covered (by decide) cov53 x,
    covered (by decide) cov59 x,
    covered (by decide) cov61 x, Bool.and_self]

def trial (n d : ℕ) : Bool := n % d^3 == 0 && squarePossible (n / d^3)

theorem trial_ok {n d x : ℕ} (hd : 0 < d) (he : n=d^3*x^2) : trial n d = true := by
  have hd3 : 0 < d^3 := by positivity
  have hdv : n % d^3 = 0 := Nat.mod_eq_zero_of_dvd ⟨x^2,he⟩
  have hq : n / d^3 = x^2 := by rw [he, Nat.mul_div_cancel_left _ hd3]
  simp [trial,hdv,hq,keep_square]

def search (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k+1, d =>
    if n*d^2 < 2^37 then trial n d || search n k (d+8) else false

theorem search_ok {n d : ℕ} (fuel z j : ℕ) (hj : j < fuel) (he : d=z+8*j)
    (hb : n*d^2<2^37) (ho : trial n d = true) : search n fuel z = true := by
  induction fuel generalizing z j with
  | zero => omega
  | succ k ih =>
    have h := Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_left n (Nat.pow_le_pow_left (show z ≤ d by omega) 2)) hb
    rw [search,ite_eq_left h,Bool.or_eq_true]
    rcases j with _|j
    · exact .inl (by rw [show z=d by omega];exact ho)
    · exact .inr (ih (z+8) j (by omega) (by omega))

theorem shape_ok {n d x : ℕ} (odd : n%2=1)
    (hd : 0 < d) (hx : 0 < x) (he : n=d^3*x^2) (hb : n*d^2<2^37) :
    search n 21 (n%8) = true := by
  have bound : d < 168 + 1 := by
    have hl : d^5 ≤ n*d^2 := by
      rw [he,show d^5 = d^3*1*d^2 by ring]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (show 1 ≤ x^2 from Nat.pow_pos hx))
    exact (Nat.pow_lt_pow_iff_left (by decide : 5 ≠ 0)).mp (lt_of_le_of_lt hl
      (lt_of_lt_of_le hb (by decide)))
  have do' : ¬2 ∣ d := fun h => by
    have h' : 2 ∣ n := by rw [he]; exact dvd_mul_of_dvd_left (h.trans (dvd_pow_self _ (by decide))) _
    omega
  have xo : ¬2 ∣ x := fun h => by
    have h' : 2 ∣ n := by rw [he]; exact dvd_mul_of_dvd_right (h.trans (dvd_pow_self _ (by decide))) _
    omega
  have dy : d^3%8=d%8 := by
    rw [Nat.pow_mod]
    have h : d%8=1 ∨ d%8=3 ∨ d%8=5 ∨ d%8=7 := by omega
    rcases h with h|h|h|h <;> rw [h]
  have xx : x^2%8=1 := by
    rw [Nat.pow_mod]
    have h : x%8=1 ∨ x%8=3 ∨ x%8=5 ∨ x%8=7 := by omega
    rcases h with h|h|h|h <;> rw [h]
  have mod : n%8=d%8 := by rw [he,Nat.mul_mod,dy,xx];simp
  exact search_ok _ _ (d/8) (by omega) (by omega) hb (trial_ok hd he)

def primePass (p n : ℕ) : Bool := n%p != 0 || n%(p*p) == 0

theorem prime_ok {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hf : Nat.Full 2 n) :
    primePass p n = true := by
  by_cases h : n%p = 0
  · have hd := hf p (Nat.mem_primeFactors.mpr ⟨hp,Nat.dvd_of_mod_eq_zero h,hn.ne'⟩)
    rw [pow_two] at hd
    simp [primePass,Nat.mod_eq_zero_of_dvd hd]
  · simp [primePass,h]

def pass (t e : ℕ) : Bool :=
  let u := t+e
  let v := distance t e
  !(u < 2^34 && (t < 2^30 || e < 2^30) &&
    u.gcd v == 1 && primePass 3 v && primePass 5 v && primePass 7 v && primePass 31 v &&
    primePass 3 u && primePass 5 u && search u 21 (u%8))

theorem possible_fails {t e : ℕ} (ht : t ∈ odds) (he : e ∈ evens) (h : Possible t e) :
    pass t e = false := by
  have ot := beq_iff_eq.mp (List.mem_filter.mp ht).2
  obtain ⟨z,hz,eq⟩ := List.mem_map.mp he
  have ez := beq_iff_eq.mp (List.mem_filter.mp hz).2
  have hu : 0 < t+e := by omega
  have hv : 0 < distance t e := by unfold distance;omega
  obtain ⟨d,x,hd,hx,hs,hb⟩ := h.shape
  have sh := shape_ok (by omega : (t+e)%2=1) hd hx hs hb
  have gap := min_lt_iff.mp h.gap
  have gp : (decide (t < 2^30) || decide (e < 2^30)) = true := by simpa using gap
  simp only [pass,h.cap,decide_true,gp,h.cop.gcd_eq_one,beq_self_eq_true,
    prime_ok (p:=3) (by decide) hv h.right,prime_ok (p:=5) (by decide) hv h.right,
    prime_ok (p:=7) (by decide) hv h.right,prime_ok (p:=31) (by decide) hv h.right,
    prime_ok (p:=3) (by decide) hu h.left,prime_ok (p:=5) (by decide) hu h.left,sh]
  rfl

def check (ts es : List ℕ) : Bool :=
  ts.all fun t => es.all fun e => pass t e

theorem finite_of_check (ok : check odds evens = true) : Finite := by
  intro t ht e he h
  have hp := List.all_eq_true.mp (List.all_eq_true.mp ok t ht) e he
  rw [possible_fails ht he h] at hp
  exact Bool.false_ne_true hp

#print axioms finite_of_check
end Erdos939.SquarePair
