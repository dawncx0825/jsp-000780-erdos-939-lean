import ZData
import FData
import FTree
namespace Erdos939.Folded.FD
open Erdos939.Large0
set_option maxRecDepth 150000
set_option maxHeartbeats 200000000
def ms : List Erdos939.Diff.Mask := [⟨1853795,3,FData.m5,ZData.m5⟩,
⟨2595313,3,FData.m7,ZData.m7⟩,
⟨4078349,4,FData.m11,ZData.m11⟩,
⟨4819867,4,FData.m13,ZData.m13⟩,
⟨6302903,5,FData.m17,ZData.m17⟩,
⟨7044421,5,FData.m19,ZData.m19⟩,
⟨8527457,5,FData.m23,ZData.m23⟩,
⟨10752011,5,FData.m29,ZData.m29⟩,
⟨11493529,5,FData.m31,ZData.m31⟩,
⟨13718083,6,FData.m37,ZData.m37⟩,
⟨15201119,6,FData.m41,ZData.m41⟩,
⟨15942637,6,FData.m43,ZData.m43⟩]
def run := row false F.tree ms
def fit := column false F.tree ms
end Erdos939.Folded.FD
