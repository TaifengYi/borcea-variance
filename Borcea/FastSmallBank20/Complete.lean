import Borcea.FastSmallBank20.Geometry
import Borcea.FastSmallBank20.Proof000
import Borcea.FastSmallBank20.Proof001
import Borcea.FastSmallBank20.Proof002
import Borcea.FastSmallBank20.Proof003
import Borcea.FastSmallBank20.Proof004
import Borcea.FastSmallBank20.Proof005
import Borcea.FastSmallBank20.Proof006

namespace Borcea.LowDegreeCover.FastSmallBank20

open FiniteCells FiniteExclusions
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

theorem bank_ok : bank.test checkLeaf=true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part000_ok,part001_ok⟩),(Bool.and_eq_true_iff.mpr ⟨part002_ok,part003_ok⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part004_ok,part005_ok⟩),(Bool.and_eq_true_iff.mpr ⟨part006_ok,(Bool.and_eq_true_iff.mpr ⟨part007_ok,part008_ok⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part009_ok,part010_ok⟩),(Bool.and_eq_true_iff.mpr ⟨part011_ok,(Bool.and_eq_true_iff.mpr ⟨part012_ok,part013_ok⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part014_ok,part015_ok⟩),(Bool.and_eq_true_iff.mpr ⟨part016_ok,(Bool.and_eq_true_iff.mpr ⟨part017_ok,part018_ok⟩)⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part019_ok,part020_ok⟩),(Bool.and_eq_true_iff.mpr ⟨part021_ok,(Bool.and_eq_true_iff.mpr ⟨part022_ok,part023_ok⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part024_ok,part025_ok⟩),(Bool.and_eq_true_iff.mpr ⟨part026_ok,(Bool.and_eq_true_iff.mpr ⟨part027_ok,part028_ok⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part029_ok,part030_ok⟩),(Bool.and_eq_true_iff.mpr ⟨part031_ok,(Bool.and_eq_true_iff.mpr ⟨part032_ok,part033_ok⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part034_ok,part035_ok⟩),(Bool.and_eq_true_iff.mpr ⟨part036_ok,(Bool.and_eq_true_iff.mpr ⟨part037_ok,part038_ok⟩)⟩)⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part039_ok,part040_ok⟩),(Bool.and_eq_true_iff.mpr ⟨part041_ok,part042_ok⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part043_ok,part044_ok⟩),(Bool.and_eq_true_iff.mpr ⟨part045_ok,(Bool.and_eq_true_iff.mpr ⟨part046_ok,part047_ok⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part048_ok,part049_ok⟩),(Bool.and_eq_true_iff.mpr ⟨part050_ok,(Bool.and_eq_true_iff.mpr ⟨part051_ok,part052_ok⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part053_ok,part054_ok⟩),(Bool.and_eq_true_iff.mpr ⟨part055_ok,(Bool.and_eq_true_iff.mpr ⟨part056_ok,part057_ok⟩)⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part058_ok,part059_ok⟩),(Bool.and_eq_true_iff.mpr ⟨part060_ok,(Bool.and_eq_true_iff.mpr ⟨part061_ok,part062_ok⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part063_ok,part064_ok⟩),(Bool.and_eq_true_iff.mpr ⟨part065_ok,(Bool.and_eq_true_iff.mpr ⟨part066_ok,part067_ok⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part068_ok,part069_ok⟩),(Bool.and_eq_true_iff.mpr ⟨part070_ok,(Bool.and_eq_true_iff.mpr ⟨part071_ok,part072_ok⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part073_ok,part074_ok⟩),(Bool.and_eq_true_iff.mpr ⟨part075_ok,(Bool.and_eq_true_iff.mpr ⟨part076_ok,part077_ok⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem covered : SmallCovered 19 inner := by
  have same : domain.val=inner := by decide +kernel
  exact same ▸ resolve bank_ok tree domain geometry

theorem degreeBound {p : ℝ} (hp : 17/10≤p) : DegreeBound 20 p := covered.degreeBound (by decide) (by decide) hp

end Borcea.LowDegreeCover.FastSmallBank20
