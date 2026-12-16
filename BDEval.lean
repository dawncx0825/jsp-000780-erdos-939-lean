import ZData
import BData
import RTree
namespace Erdos939.Folded.BD
open Erdos939.Large0
set_option maxRecDepth 150000
set_option maxHeartbeats 200000000
def ms : List Erdos939.Diff.Mask := [⟨1853795,3,BData.m5,ZData.m5⟩,
⟨2595313,3,BData.m7,ZData.m7⟩,
⟨4078349,4,BData.m11,ZData.m11⟩,
⟨4819867,4,BData.m13,ZData.m13⟩,
⟨6302903,5,BData.m17,ZData.m17⟩,
⟨7044421,5,BData.m19,ZData.m19⟩,
⟨8527457,5,BData.m23,ZData.m23⟩,
⟨10752011,5,BData.m29,ZData.m29⟩,
⟨11493529,5,BData.m31,ZData.m31⟩,
⟨13718083,6,BData.m37,ZData.m37⟩,
⟨15201119,6,BData.m41,ZData.m41⟩,
⟨15942637,6,BData.m43,ZData.m43⟩]
def run := row true R.tree ms
def fit := column true R.tree ms
end Erdos939.Folded.BD
