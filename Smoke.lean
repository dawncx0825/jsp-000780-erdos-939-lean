import Sound780

namespace Erdos939.Fast

theorem test42 : run 42 = true := by native_decide
example : (enumerate4 (2^42)).length = 9325 := by native_decide
example : check [1,15,16] = false := by native_decide
example : check [1,17,16] = false := by native_decide
example : check [1,17,32] = true := by native_decide
#print axioms test42

end Erdos939.Fast
