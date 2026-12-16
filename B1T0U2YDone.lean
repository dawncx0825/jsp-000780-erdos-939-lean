import B1T0U2YPart000
import B1T0U2YPart001
import B1T0U2YPart002
import Row2R1T2
namespace Erdos939.Folded.B1T0U2Y
open Erdos939.Large0
set_option maxRecDepth 150000
set_option maxHeartbeats 200000000
open Erdos939.Cover
theorem done : ∀ x ∈ values 2 1 2, (bounded 65184040826194134018 BD.run) x = true := by
  rw [checkedRow2R1T2]
  unfold Row2R1T2
  exact step yes0 ( step yes1 ( step yes2 ( last)))
#print axioms done
end Erdos939.Folded.B1T0U2Y
