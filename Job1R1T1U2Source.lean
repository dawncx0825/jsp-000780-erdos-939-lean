import Batch
import Job1R1T1U2Base
import Row0R1T1
import Row2R1T2
import Labels74
namespace Erdos939.Batch.Job1R1T1U2
set_option maxRecDepth 300000
set_option maxHeartbeats 400000000
open Erdos939.Cover
theorem source : (values 0 1 1).filter (less 65184040826194134018) = baseX := by
  rw [checkedRow0R1T1,Row0R1T1,List.filter_flatten]
  apply beq_iff_eq.mp
  decide +kernel
theorem target : values 2 1 2 = baseY := by
  rw [checkedRow2R1T2]
  apply beq_iff_eq.mp
  decide +kernel
#print axioms source
#print axioms target
end Erdos939.Batch.Job1R1T1U2
