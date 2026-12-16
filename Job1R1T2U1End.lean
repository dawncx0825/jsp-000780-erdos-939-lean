import Job1R1T2U1Source
import Job1R1T2U1Part000
import Job1R1T2U1Part001
import Job1R1T2U1Part002
import Job1R1T2U1Part003
import Job1R1T2U1Part004
import Job1R1T2U1Part005
import Job1R1T2U1Part006
import Job1R1T2U1Part007
import Job1R1T2U1Part008
import Job1R1T2U1Part009
namespace Erdos939.Batch.Job1R1T2U1
set_option maxRecDepth 300000
set_option maxHeartbeats 400000000
def blocks : List Block := [q0,q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11,q12,q13,q14,q15,q16,q17,q18,q19,q20,q21,q22,q23,q24,q25,q26,q27,q28,q29,q30,q31,q32,q33,q34,q35,q36,q37,q38,q39,q40,q41,q42,q43,q44,q45,q46,q47,q48,q49,q50,q51,q52,q53,q54,q55,q56,q57,q58,q59,q60,q61,q62,q63,q64,q65,q66,q67,q68,q69,q70,q71,q72,q73,q74,q75,q76,q77,q78,q79]
theorem finished : Erdos939.Cover.Pending 1 (1,2,1) := by
  apply works (s:=1) (qs:=blocks) (by decide) source target
  · decide +kernel
  · simp only [blocks,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨ok0,ok1,ok2,ok3,ok4,ok5,ok6,ok7,ok8,ok9,ok10,ok11,ok12,ok13,ok14,ok15,ok16,ok17,ok18,ok19,ok20,ok21,ok22,ok23,ok24,ok25,ok26,ok27,ok28,ok29,ok30,ok31,ok32,ok33,ok34,ok35,ok36,ok37,ok38,ok39,ok40,ok41,ok42,ok43,ok44,ok45,ok46,ok47,ok48,ok49,ok50,ok51,ok52,ok53,ok54,ok55,ok56,ok57,ok58,ok59,ok60,ok61,ok62,ok63,ok64,ok65,ok66,ok67,ok68,ok69,ok70,ok71,ok72,ok73,ok74,ok75,ok76,ok77,ok78,ok79⟩
#print axioms finished
end Erdos939.Batch.Job1R1T2U1
