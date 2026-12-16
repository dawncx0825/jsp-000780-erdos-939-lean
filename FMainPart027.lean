import FMainPart000
import Pieces
import FDEval
import Row0R1T2
namespace Erdos939.Folded.FMain
open Erdos939.Large0
set_option maxRecDepth 150000
set_option maxHeartbeats 200000000
open Erdos939.Cover
def chunks27 : List (List Nat) := [
Batch.unpack 8 0x1dc3d38402c1c4664406670d3d82be9828216f2fc01e7e9182d6004057d9e07d3aeb120b15f05e8de92791a79e4404b1478c924b82e34150eac18e4fb0dd5048403fef36f52f29c4fd1,
Batch.unpack 8 0x72aa911f3aca4d37c419545d06220da1588105953205e05c752344413a46fd15fafa3cba1044f19143344537d0c40d2be64e15f9168351027d4e46c57f714e9c4089f02fa16b1bd1501,
Batch.unpack 8 0x1b430c56b99f67c6cc458c5c0f62029726a5113fa49ac68d78dbc38447d17ef650ab73e1710e6e03518d9c2ea0244339be4190f35e9ef210b83f6d269dcb751ec4205fa0ba4c4f7b8d61,
Batch.unpack 8 0x404330a8955ac96d884d6587139f7bbddf14130d85af13c39f507744b1df5a08cac98cd461286e830cd774a9bd3c492da97f304a7095f81214ad2dd431dd8bd0447897a0be0c0baa92a1,
Batch.unpack 7 0x1d4e850223fb7ba42316be9e33f76cf77bd3058cf7b992df4d5851515b2cabbc6302ef4df854eb4115144926c88714cb64feba1064348c05190143cdccd00de791]
theorem yes27 : Tested test Row0R1T2p27 := by
  apply matchList (ls:=chunks27)
  · decide +kernel
  unfold chunks27
  exact step (fromAll (by decide +kernel)) ( step (fromAll (by decide +kernel)) ( step (fromAll (by decide +kernel)) ( step (fromAll (by decide +kernel)) ( step (fromAll (by decide +kernel)) ( last)))))
end Erdos939.Folded.FMain
