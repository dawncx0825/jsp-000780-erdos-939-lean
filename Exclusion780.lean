import Reduce74
import Labels74
import LeftEnd15
import ab.Assemble15
import B1T0U2Clear
import Job0R1T1U2End
import Job1R1T1U2End
import ForwardClear74
import Job0R1T2U1End
import Job1R1T2U1End
import Job0R1T2U2End
import Job1R1T2U2End
import C3T2U2Clear
import B5T2U2Clear
import A7T2U2Clear
import A9T1U2Clear
import C9T2U1Clear
import Job0R9T2U2End
import Job1R9T2U2End
import A11T2U2Clear
import A13T2U2Clear

namespace Erdos939.Folded
open Erdos939.Cover Erdos939.Large0

/-- All fourteen residue/type labels in both orientations. -/
theorem allLabels : ∀ j ∈ labels, Pending 0 j ∧ Pending 1 j := by
  simp only [labels,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨⟨B1T0U2Clear 0,B1T0U2Clear 1⟩,
    ⟨Batch.Job0R1T1U2.finished,Batch.Job1R1T1U2.finished⟩,
    ⟨bothForward 0 (by decide),bothForward 1 (by decide)⟩,
    ⟨Batch.Job0R1T2U1.finished,Batch.Job1R1T2U1.finished⟩,
    ⟨Batch.Job0R1T2U2.finished,Batch.Job1R1T2U2.finished⟩,
    ⟨C3T2U2Clear 0,C3T2U2Clear 1⟩,
    ⟨B5T2U2Clear 0,B5T2U2Clear 1⟩,
    ⟨A7T2U2Clear 0,A7T2U2Clear 1⟩,
    ⟨A9T1U2Clear 0,A9T1U2Clear 1⟩,
    ⟨C9T2U1Clear 0,C9T2U1Clear 1⟩,
    ⟨Batch.Job0R9T2U2.finished,Batch.Job1R9T2U2.finished⟩,
    ⟨A11T2U2Clear 0,A11T2U2Clear 1⟩,
    ⟨A13T2U2Clear 0,A13T2U2Clear 1⟩,
    ⟨Left15.finished,Pack15.finished⟩⟩

theorem obstruction : ¬ Triple :=
  direct_close global74 noEvenSum noSquarePair (of_labels allLabels)

#print axioms allLabels
#print axioms obstruction
end Erdos939.Folded
