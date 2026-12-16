import A9T1U2YPart000
import A9T1U2YPart001
import Row2R9T2
namespace Erdos939.Folded.A9T1U2Y
open Erdos939.Large0
set_option maxRecDepth 150000
set_option maxHeartbeats 200000000
open Erdos939.Cover
theorem done : ∀ x ∈ values 2 9 2, (bounded 11151673979610698202 AD.run) x = true := by
  rw [checkedRow2R9T2]
  unfold Row2R9T2
  exact step yes0 ( step yes1 ( last))
#print axioms done
end Erdos939.Folded.A9T1U2Y
