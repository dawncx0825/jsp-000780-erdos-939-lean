import Combine74
import Global74
import C62Assemble
import C62Exclude
import SqClose
import Classification780
namespace Erdos939.Cover

theorem noEvenSum : EvenC :=
  @C62.no_even_sum global74 (@C62.exclude)

theorem noSquarePair : SquareCase :=
  fun {e q u v} => @no_odd_square_pair780 e q u v global74

theorem by_remaining (cert : Remaining) : ¬Triple :=
  close global74 noEvenSum noSquarePair cert

theorem answer_of_remaining (cert : Remaining) :
    ¬ (∀ r ≥ 4, (Erdos939Sums r).Nonempty) :=
  answer780 (by_remaining cert)

#print axioms noEvenSum
#print axioms noSquarePair
#print axioms by_remaining
#print axioms answer_of_remaining
end Erdos939.Cover
