import Borcea.FastSmallBank18.Geometry
import Borcea.FastSmallBank18.Proof000
import Borcea.FastSmallBank18.Proof001
import Borcea.FastSmallBank18.Proof002
import Borcea.FastSmallBank18.Proof003
import Borcea.SumFastSmallBank18.Proof004
import Borcea.SumFastSmallBank18.Proof005
import Borcea.SumFastSmallBank18.Proof006
import Borcea.FastSmallBank18.Proof007

namespace Borcea.LowDegreeCover.SumFastSmallBank18
open Borcea.LowDegreeCover.FastSmallBank18

open FiniteCells FiniteExclusions
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

theorem bank_ok : bank.test checkLeaf=true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part000_ok,part001_ok⟩),(Bool.and_eq_true_iff.mpr ⟨part002_ok,(Bool.and_eq_true_iff.mpr ⟨part003_ok,part004_ok⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part005_ok,(Bool.and_eq_true_iff.mpr ⟨part006_ok,part007_ok⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨part008_ok,(Bool.and_eq_true_iff.mpr ⟨part009_ok,part010_ok⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part011_ok,(Bool.and_eq_true_iff.mpr ⟨part012_ok,part013_ok⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨part014_ok,(Bool.and_eq_true_iff.mpr ⟨part015_ok,part016_ok⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part017_ok,(Bool.and_eq_true_iff.mpr ⟨part018_ok,part019_ok⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨part020_ok,(Bool.and_eq_true_iff.mpr ⟨part021_ok,part022_ok⟩)⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part023_ok,(Bool.and_eq_true_iff.mpr ⟨part024_ok,part025_ok⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨part026_ok,(Bool.and_eq_true_iff.mpr ⟨part027_ok,part028_ok⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part029_ok,(Bool.and_eq_true_iff.mpr ⟨part030_ok,part031_ok⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨part032_ok,(Bool.and_eq_true_iff.mpr ⟨part033_ok,part034_ok⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part035_ok,(Bool.and_eq_true_iff.mpr ⟨part036_ok,part037_ok⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨part038_ok,(Bool.and_eq_true_iff.mpr ⟨part039_ok,part040_ok⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part041_ok,(Bool.and_eq_true_iff.mpr ⟨part042_ok,part043_ok⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨part044_ok,(Bool.and_eq_true_iff.mpr ⟨part045_ok,part046_ok⟩)⟩)⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part047_ok,part048_ok⟩),(Bool.and_eq_true_iff.mpr ⟨part049_ok,(Bool.and_eq_true_iff.mpr ⟨part050_ok,part051_ok⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part052_ok,(Bool.and_eq_true_iff.mpr ⟨part053_ok,part054_ok⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨part055_ok,(Bool.and_eq_true_iff.mpr ⟨part056_ok,part057_ok⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part058_ok,(Bool.and_eq_true_iff.mpr ⟨part059_ok,part060_ok⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨part061_ok,(Bool.and_eq_true_iff.mpr ⟨part062_ok,part063_ok⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part064_ok,(Bool.and_eq_true_iff.mpr ⟨part065_ok,part066_ok⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨part067_ok,(Bool.and_eq_true_iff.mpr ⟨part068_ok,part069_ok⟩)⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part070_ok,(Bool.and_eq_true_iff.mpr ⟨part071_ok,part072_ok⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨part073_ok,(Bool.and_eq_true_iff.mpr ⟨part074_ok,part075_ok⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part076_ok,(Bool.and_eq_true_iff.mpr ⟨part077_ok,part078_ok⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨part079_ok,(Bool.and_eq_true_iff.mpr ⟨part080_ok,part081_ok⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part082_ok,(Bool.and_eq_true_iff.mpr ⟨part083_ok,part084_ok⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨part085_ok,(Bool.and_eq_true_iff.mpr ⟨part086_ok,part087_ok⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part088_ok,(Bool.and_eq_true_iff.mpr ⟨part089_ok,part090_ok⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨part091_ok,(Bool.and_eq_true_iff.mpr ⟨part092_ok,part093_ok⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem covered : SmallCovered 17 inner := by
  have same : domain.val=inner := by decide +kernel
  exact same ▸ resolve bank_ok tree domain geometry

theorem degreeBound {p : ℝ} (hp : 17/10≤p) : DegreeBound 18 p := covered.degreeBound (by decide) (by decide) hp

end Borcea.LowDegreeCover.SumFastSmallBank18
