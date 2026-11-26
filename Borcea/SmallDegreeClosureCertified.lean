import Borcea.SmallDegreeClosureQuartic
import Borcea.QuarticGridCertificates.Complete

namespace Borcea

theorem degreeBound_four_fiveThirds {p : ℝ} (hp : 5/3 ≤ p) : DegreeBound 4 p :=
  QuarticEndpoint.Grid.degree_four_of_grid QuarticEndpoint.Grid.Generated.covered hp

end Borcea
