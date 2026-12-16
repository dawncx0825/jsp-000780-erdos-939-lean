import SqPrime
import SquareCheck780

namespace SqLite
set_option maxRecDepth 20000
theorem congr_search (n k d : ℕ) : search n k d = Erdos939.SquarePair.search n k d := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    rw [search,Erdos939.SquarePair.search,ih] <;> rfl


theorem raw_of_run {x y : List ℕ} (h : run x y = true) {t e : ℕ} (ht : t ∈ x) (he : e ∈ y) :
    raw t e = true :=
  List.all_eq_true.mp (List.all_eq_true.mp h t ht) e he

#print axioms congr_search
end SqLite
