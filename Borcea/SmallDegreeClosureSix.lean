import Borcea.FastSixTail.CompleteStaged
import Borcea.LowDegreeNormalization

namespace Borcea

theorem degreeBound_six_seventeenTenths {p : ℝ} (hp : 17/10≤p) : DegreeBound 6 p := by
  apply LowDegreeCover.degreeBound_of_inner (m:=5) (by decide) (by decide) _ hp
  rintro w hz hv ⟨c,hc⟩ hw
  exact LowDegreeCover.FastSixTail.covered w hz hv c hc hw

end Borcea
