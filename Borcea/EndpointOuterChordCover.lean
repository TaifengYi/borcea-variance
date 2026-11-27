import Borcea.EndpointOuterChordRows0
import Borcea.EndpointOuterChordRows1
import Borcea.EndpointOuterChordRows2
import Borcea.EndpointOuterChordRows3
import Borcea.EndpointOuterChordRows4
import Borcea.EndpointOuterChordRows5
import Borcea.EndpointOuterChordRows6
import Borcea.EndpointOuterChordRows7

namespace Borcea.OuterChord
set_option maxRecDepth 120000
set_option maxHeartbeats 0

private theorem decimalCovered : Covered 1.325 2.25 (1/6) 0.35 :=
  (radius_cut (radius_cut (ratio_cut (ratio_cut (radius_cut (ratio_cut (radius_cut (ratio_cut (radius_cut (ratio_cut outerChord1 outerChord2) outerChord3) (radius_cut outerChord4 outerChord5)) (ratio_cut outerChord6 outerChord7)) (radius_cut (radius_cut outerChord8 outerChord9) outerChord10)) (ratio_cut (radius_cut outerChord11 outerChord12) outerChord13)) (radius_cut (radius_cut (ratio_cut outerChord14 outerChord15) outerChord16) outerChord17)) (radius_cut (ratio_cut (radius_cut (ratio_cut outerChord18 outerChord19) outerChord20) (radius_cut (ratio_cut outerChord21 (radius_cut outerChord22 outerChord23)) outerChord24)) (ratio_cut outerChord25 outerChord26))) (ratio_cut (ratio_cut (radius_cut outerChord27 outerChord28) outerChord29) (radius_cut outerChord30 outerChord31))) (ratio_cut (radius_cut (ratio_cut outerChord32 outerChord33) outerChord34) (radius_cut outerChord35 outerChord36)))

theorem covered : Covered (53/40) (9/4) (1/6) (7/20) := by
  convert decimalCovered using 1 <;> norm_num

end Borcea.OuterChord
