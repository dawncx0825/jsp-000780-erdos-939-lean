import Batch
import Job1R9T2U2Base
import Row0R9T2
import Row2R9T2
import Labels74
namespace Erdos939.Batch.Job1R9T2U2
set_option maxRecDepth 300000
set_option maxHeartbeats 400000000
open Erdos939.Cover
theorem source : (values 0 9 2).filter (less 11151673979610698202) = baseX := by
  rw [checkedRow0R9T2,Row0R9T2,List.filter_flatten]
  apply beq_iff_eq.mp
  decide +kernel
theorem target : values 2 9 2 = baseY := by
  rw [checkedRow2R9T2]
  apply beq_iff_eq.mp
  decide +kernel
#print axioms source
#print axioms target
end Erdos939.Batch.Job1R9T2U2
