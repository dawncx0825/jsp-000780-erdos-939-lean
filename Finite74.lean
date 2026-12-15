import Sound780
import Bridge780

/- This alternative full-range finite calculation adds compiler trust.
   It must be kept separate from the kernel-only proof. -/
namespace Erdos939.Fast

theorem compilerCheck74 : run 74 = true := by native_decide
theorem verifiedWithCompiler : ExcludeBelow (2^74) := exclude compilerCheck74

#print axioms compilerCheck74
#print axioms verifiedWithCompiler
end Erdos939.Fast
