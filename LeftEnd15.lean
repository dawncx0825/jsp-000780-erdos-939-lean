import LeftSource15
import LeftSet00
import LeftSet01
import LeftSet02
import LeftSet03
import LeftSet04
import LeftSet05
import LeftSet06
import LeftSet07
import LeftSet08
import LeftSet09
import LeftSet10
import LeftSet11
import LeftSet12
import LeftSet13
import LeftSet14
import LeftSet15
namespace Erdos939.Left15
open Erdos939.Pack15 (unpack)
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
def allGroups : List Group := [qh67g15, qh66g15, qh65g15, qh65g5, qh65g3, qh65g1, qh64g15, qh64g5, qh64g3, qh64g1, qh63g15, qh63g5, qh63g3, qh63g1, qh62g15, qh62g5, qh62g3, qh62g1, qh61g15, qh61g5, qh61g3, qh61g1, qh60g15, qh60g5, qh60g3, qh60g1, qh59g15, qh59g5, qh59g3, qh59g1, qh58g15, qh58g5, qh58g3, qh58g1, qh57g15, qh57g5, qh57g3, qh57g1, qh56g15, qh56g5, qh56g3, qh56g1, qh55g15, qh55g5, qh55g3, qh55g1, qh54g15, qh54g5, qh54g3, qh54g1, qh53g15, qh53g5, qh53g3, qh53g1, qh52g15, qh52g5, qh52g3, qh52g1, qh51g15, qh51g5, qh51g3, qh51g1, qh50g15, qh50g5, qh50g3, qh50g1, qh49g15, qh49g5, qh49g3, qh49g1, qh48g15, qh48g5, qh48g3, qh48g1, qh47g15, qh47g5, qh47g3, qh47g1, qh46g15, qh46g5, qh46g3, qh46g1, qh45g15, qh45g5, qh45g3, qh45g1, qh44g15, qh44g5, qh44g3, qh44g1, qh43g15, qh43g5, qh43g3, qh43g1, qh42g15, qh42g5, qh42g3, qh42g1]
theorem finished : Erdos939.Cover.Pending 0 (15,2,2) := by
  apply complete (qs:=allGroups)
  · decide +kernel
  · simp only [allGroups,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨okh67g15, okh66g15, okh65g15, okh65g5, okh65g3, okh65g1, okh64g15, okh64g5, okh64g3, okh64g1, okh63g15, okh63g5, okh63g3, okh63g1, okh62g15, okh62g5, okh62g3, okh62g1, okh61g15, okh61g5, okh61g3, okh61g1, okh60g15, okh60g5, okh60g3, okh60g1, okh59g15, okh59g5, okh59g3, okh59g1, okh58g15, okh58g5, okh58g3, okh58g1, okh57g15, okh57g5, okh57g3, okh57g1, okh56g15, okh56g5, okh56g3, okh56g1, okh55g15, okh55g5, okh55g3, okh55g1, okh54g15, okh54g5, okh54g3, okh54g1, okh53g15, okh53g5, okh53g3, okh53g1, okh52g15, okh52g5, okh52g3, okh52g1, okh51g15, okh51g5, okh51g3, okh51g1, okh50g15, okh50g5, okh50g3, okh50g1, okh49g15, okh49g5, okh49g3, okh49g1, okh48g15, okh48g5, okh48g3, okh48g1, okh47g15, okh47g5, okh47g3, okh47g1, okh46g15, okh46g5, okh46g3, okh46g1, okh45g15, okh45g5, okh45g3, okh45g1, okh44g15, okh44g5, okh44g3, okh44g1, okh43g15, okh43g5, okh43g3, okh43g1, okh42g15, okh42g5, okh42g3, okh42g1⟩
#print axioms finished
end Erdos939.Left15
