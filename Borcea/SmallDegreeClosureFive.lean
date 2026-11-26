import Borcea.FiveScalar.CompleteGrouped
import Borcea.LowDegreeNormalization

namespace Borcea

theorem degreeBound_five_seventeenTenths {p : ℝ} (hp : 17/10≤p) : DegreeBound 5 p := by
  apply LowDegreeCover.degreeBound_of_inner (m:=4) (by decide) (by decide) _ hp
  rintro w hz hv ⟨c,hc⟩ hw
  exact LowDegreeCover.FiveScalar.covered w hz hv c hc hw

end Borcea
