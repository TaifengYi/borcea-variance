import Borcea.FastSmallBank19.Geometry
import Borcea.FastSmallBank19.Proof000
import Borcea.FastSmallBank19.Proof001
import Borcea.FastSmallBank19.Proof002
import Borcea.FastSmallBank19.Proof003
import Borcea.FastSmallBank19.Proof004
import Borcea.FastSmallBank19.Proof005
import Borcea.FastSmallBank19.Proof006
import Borcea.FastSmallBank19.Proof007

namespace Borcea.LowDegreeCover.FastSmallBank19

open FiniteCells FiniteExclusions
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

theorem bank_ok : bank.test checkLeaf=true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part000_ok,part001_ok⟩),(Bool.and_eq_true_iff.mpr ⟨part002_ok,(Bool.and_eq_true_iff.mpr ⟨part003_ok,part004_ok⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part005_ok,part006_ok⟩),(Bool.and_eq_true_iff.mpr ⟨part007_ok,(Bool.and_eq_true_iff.mpr ⟨part008_ok,part009_ok⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part010_ok,part011_ok⟩),(Bool.and_eq_true_iff.mpr ⟨part012_ok,(Bool.and_eq_true_iff.mpr ⟨part013_ok,part014_ok⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part015_ok,(Bool.and_eq_true_iff.mpr ⟨part016_ok,part017_ok⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨part018_ok,(Bool.and_eq_true_iff.mpr ⟨part019_ok,part020_ok⟩)⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part021_ok,part022_ok⟩),(Bool.and_eq_true_iff.mpr ⟨part023_ok,(Bool.and_eq_true_iff.mpr ⟨part024_ok,part025_ok⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part026_ok,(Bool.and_eq_true_iff.mpr ⟨part027_ok,part028_ok⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨part029_ok,(Bool.and_eq_true_iff.mpr ⟨part030_ok,part031_ok⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part032_ok,part033_ok⟩),(Bool.and_eq_true_iff.mpr ⟨part034_ok,(Bool.and_eq_true_iff.mpr ⟨part035_ok,part036_ok⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part037_ok,(Bool.and_eq_true_iff.mpr ⟨part038_ok,part039_ok⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨part040_ok,(Bool.and_eq_true_iff.mpr ⟨part041_ok,part042_ok⟩)⟩)⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part043_ok,part044_ok⟩),(Bool.and_eq_true_iff.mpr ⟨part045_ok,(Bool.and_eq_true_iff.mpr ⟨part046_ok,part047_ok⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part048_ok,part049_ok⟩),(Bool.and_eq_true_iff.mpr ⟨part050_ok,(Bool.and_eq_true_iff.mpr ⟨part051_ok,part052_ok⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part053_ok,part054_ok⟩),(Bool.and_eq_true_iff.mpr ⟨part055_ok,(Bool.and_eq_true_iff.mpr ⟨part056_ok,part057_ok⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part058_ok,(Bool.and_eq_true_iff.mpr ⟨part059_ok,part060_ok⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨part061_ok,(Bool.and_eq_true_iff.mpr ⟨part062_ok,part063_ok⟩)⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part064_ok,part065_ok⟩),(Bool.and_eq_true_iff.mpr ⟨part066_ok,(Bool.and_eq_true_iff.mpr ⟨part067_ok,part068_ok⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part069_ok,(Bool.and_eq_true_iff.mpr ⟨part070_ok,part071_ok⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨part072_ok,(Bool.and_eq_true_iff.mpr ⟨part073_ok,part074_ok⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part075_ok,part076_ok⟩),(Bool.and_eq_true_iff.mpr ⟨part077_ok,(Bool.and_eq_true_iff.mpr ⟨part078_ok,part079_ok⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part080_ok,(Bool.and_eq_true_iff.mpr ⟨part081_ok,part082_ok⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨part083_ok,(Bool.and_eq_true_iff.mpr ⟨part084_ok,part085_ok⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem covered : SmallCovered 18 inner := by
  have same : domain.val=inner := by decide +kernel
  exact same ▸ resolve bank_ok tree domain geometry

theorem degreeBound {p : ℝ} (hp : 17/10≤p) : DegreeBound 19 p := covered.degreeBound (by decide) (by decide) hp

end Borcea.LowDegreeCover.FastSmallBank19
