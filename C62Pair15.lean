import C62W1
import C62B15P0
import C62B15P1
import C62B15P2
import C62B15P3
import C62B15P4
import C62B15P5
namespace Erdos939.C62
set_option maxRecDepth 50000
theorem coverX15 : run z1 O15 = true := by
  unfold O15
  refine run_cons cert15_0 ?_
  refine run_cons cert15_1 ?_
  refine run_cons cert15_2 ?_
  refine run_cons cert15_3 ?_
  refine run_cons cert15_4 ?_
  refine run_cons cert15_5 ?_
  refine run_cons cert15_6 ?_
  refine run_cons cert15_7 ?_
  refine run_cons cert15_8 ?_
  refine run_cons cert15_9 ?_
  refine run_cons cert15_10 ?_
  refine run_cons cert15_11 ?_
  refine run_cons cert15_12 ?_
  refine run_cons cert15_13 ?_
  refine run_cons cert15_14 ?_
  refine run_cons cert15_15 ?_
  refine run_cons cert15_16 ?_
  refine run_cons cert15_17 ?_
  refine run_cons cert15_18 ?_
  refine run_cons cert15_19 ?_
  refine run_cons cert15_20 ?_
  refine run_cons cert15_21 ?_
  rfl
#print axioms coverX15

end Erdos939.C62
