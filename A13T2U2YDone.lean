import A13T2U2YPart000
import A13T2U2YPart001
import A13T2U2YPart002
import A13T2U2YPart003
import A13T2U2YPart004
import A13T2U2YPart005
import Table2R13T2
namespace Erdos939.Folded.A13T2U2Y
open Erdos939.Large0
set_option maxRecDepth 150000
set_option maxHeartbeats 200000000
open Erdos939.Cover
theorem done : ∀ x ∈ values 2 13 2, (bounded 111731797220485658126 AD.run) x = true := by
  rw [checkedRow2R13T2]
  unfold Row2R13T2
  exact step yes0 ( step yes1 ( step yes2 ( step yes3 ( step yes4 ( step yes5 ( step yes6 ( step yes7 ( step yes8 ( step yes9 ( step yes10 ( last)))))))))))
#print axioms done
end Erdos939.Folded.A13T2U2Y
