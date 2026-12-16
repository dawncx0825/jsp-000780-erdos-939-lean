import Init
namespace SqLite
def rootsAux780 (e budget : Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | fuel+1, i, acc =>
    if i^e ≤ budget then rootsAux780 e budget fuel (i+1) (i::acc) else acc

def roots780 (e budget : Nat) : List Nat := rootsAux780 e budget budget 1 []

def squarefreeAux780 (n : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | fuel+1, d =>
    if n < d*d then true
    else if n % (d*d) = 0 then false else squarefreeAux780 n fuel (d+1)

def squarefree780 (n : Nat) : Bool := squarefreeAux780 n n 2

def coefficients780 (budget : Nat) : List Nat :=
  (roots780 7 budget).flatMap fun w =>
  (roots780 6 (budget / w^7)).flatMap fun z =>
  ((roots780 5 (budget / (z^6*w^7))).filter fun y => squarefree780 (y*z*w)).map
    fun y => y^5 * (z^6 * w^7)

def enumerate4With (bound cap : Nat) : List Nat :=
  (coefficients780 (min (bound-1) (cap-1))).flatMap fun c =>
    (roots780 4 ((bound-1) / c)).map fun x => x^4*c

def enumerate4 (bound : Nat) : List Nat := enumerate4With bound bound

def odds : List Nat :=
  (enumerate4 (2^34)).filter fun t => t%2 == 1

def evens : List Nat :=
  ((enumerate4 (2^36)).filter fun t => t%16 == 0).map (·/4)

def distance (t e : Nat) := t-e+(e-t)

def sq8 : Nat := 19

def sq315 : Nat := 2090063565714840975507439857922816666769869446553589086373611783807712085642474615483150696979

def sq143 : Nat := 12337925766874303876000583143494390993435

def sq323 : Nat := 4341437005659545356311106875435249476073376895144305954155417450284306736590537326127758294319635

def sq667 : Nat := 23921134615710081803813205065126949014494889956005559412592256605230168427806651291098833792239843776328286105791500976159449908853562896422428708725352164064531271593724336268645919248941339358863955

def sq1147 : Nat := 240355483904209556250117814217988047853750090996989245239213756864721840918091756156358578476895540629567895600371917725012011914877156072965119863964107061083975624641898967745958324491973784849172320774103970469743703673577470536478499541608894153796970941488230661536224972592482038551044692071406062434779828958411136036620800636586916120211

def sq41 : Nat := 1870503675703

def sq43 : Nat := 3678700564051

def sq47 : Nat := 4626135339999

def sq53 : Nat := 5310023542746835

def sq59 : Nat := 156326468341437115

def sq61 : Nat := 1662926210933060155

def squarePossible (t : Nat) : Bool :=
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

def trial (n d : Nat) : Bool := n % d^3 == 0 && squarePossible (n / d^3)

def search (n : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | k+1, d =>
    if n*d^2 < 2^37 then trial n d || search n k (d+8) else false

def primePass (p n : Nat) : Bool := n%p != 0 || n%(p*p) == 0

def pass (t e : Nat) : Bool :=
  let u := t+e
  let v := distance t e
  !(u < 2^34 && (t < 2^30 || e < 2^30) &&
    u.gcd v == 1 && primePass 3 v && primePass 5 v && primePass 7 v && primePass 31 v &&
    primePass 3 u && primePass 5 u && search u 21 (u%8))

def check (ts es : List Nat) : Bool :=
  ts.all fun t => es.all fun e => pass t e
end SqLite
