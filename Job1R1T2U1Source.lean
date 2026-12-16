import Batch
import Job1R1T2U1Base
import Row0R1T2
import Row2R1T1
import Labels74
namespace Erdos939.Batch.Job1R1T2U1
set_option maxRecDepth 300000
set_option maxHeartbeats 400000000
open Erdos939.Cover
theorem source : (values 0 1 2).filter (less 7860403883013639490) = baseX := by
  rw [checkedRow0R1T2,Row0R1T2,List.filter_flatten]
  apply beq_iff_eq.mp
  decide +kernel
theorem target : values 2 1 1 = baseY := by
  rw [checkedRow2R1T1]
  apply beq_iff_eq.mp
  decide +kernel
#print axioms source
#print axioms target
end Erdos939.Batch.Job1R1T2U1
