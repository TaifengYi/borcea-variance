import Borcea.MiddlePanels24.Complete
import Borcea.MiddlePanels25.Complete
import Borcea.MiddlePanels26.Complete
import Borcea.MiddlePanels27.Complete
import Borcea.MiddlePanels28.Complete
import Borcea.MiddlePanels29.Complete
import Borcea.MiddlePanels30.Complete
import Borcea.MiddlePanels31.Complete
import Borcea.MiddlePanels32.Complete
import Borcea.MiddlePanels33.Complete
import Borcea.MiddlePanels34.Complete
import Borcea.MiddlePanels35.Complete
import Borcea.MiddlePanels36.Complete
import Borcea.MiddlePanels37.Complete

namespace Borcea.LowDegreeCover.MiddlePanels

/-- The individually verified dyadic covers for degrees 24 through 37. -/
theorem degreeBound_range {n : ℕ} (low : 24 ≤ n) (high : n ≤ 37) {p : ℝ}
    (hp : 17/10 ≤ p) : DegreeBound n p := by
  interval_cases n
  · exact Degree24.degreeBound hp
  · exact Degree25.degreeBound hp
  · exact Degree26.degreeBound hp
  · exact Degree27.degreeBound hp
  · exact Degree28.degreeBound hp
  · exact Degree29.degreeBound hp
  · exact Degree30.degreeBound hp
  · exact Degree31.degreeBound hp
  · exact Degree32.degreeBound hp
  · exact Degree33.degreeBound hp
  · exact Degree34.degreeBound hp
  · exact Degree35.degreeBound hp
  · exact Degree36.degreeBound hp
  · exact Degree37.degreeBound hp

end Borcea.LowDegreeCover.MiddlePanels
