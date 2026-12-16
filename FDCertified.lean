import Agrees
import FDEval
namespace Erdos939.Folded.FD
open Erdos939.Large0
set_option maxRecDepth 150000
set_option maxHeartbeats 200000000
open Erdos939.Diff
theorem certified : Certified ms := by
  constructor
  · decide +kernel
  intro d hd
  simp only [ms,List.all_cons,List.all_nil,containsE,Bool.and_true,Agrees.same5,Agrees.same7,Agrees.same11,Agrees.same13,Agrees.same17,Agrees.same19,Agrees.same23,Agrees.same29,Agrees.same31,Agrees.same37,Agrees.same41,Agrees.same43,Bool.and_assoc,goodE] at *
  exact hd
#print axioms certified
end Erdos939.Folded.FD
