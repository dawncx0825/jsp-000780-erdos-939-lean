import ZData
import AData
import RTree
namespace Erdos939.Folded.AD
open Erdos939.Large0
set_option maxRecDepth 150000
set_option maxHeartbeats 200000000
def ms : List Erdos939.Diff.Mask := [⟨1853795,3,AData.m5,ZData.m5⟩,
⟨2595313,3,AData.m7,ZData.m7⟩,
⟨4078349,4,AData.m11,ZData.m11⟩,
⟨4819867,4,AData.m13,ZData.m13⟩,
⟨6302903,5,AData.m17,ZData.m17⟩,
⟨7044421,5,AData.m19,ZData.m19⟩,
⟨8527457,5,AData.m23,ZData.m23⟩,
⟨10752011,5,AData.m29,ZData.m29⟩,
⟨11493529,5,AData.m31,ZData.m31⟩,
⟨13718083,6,AData.m37,ZData.m37⟩,
⟨15201119,6,AData.m41,ZData.m41⟩,
⟨15942637,6,AData.m43,ZData.m43⟩]
def run := row true R.tree ms
def fit := column true R.tree ms
end Erdos939.Folded.AD
