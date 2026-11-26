import Borcea.FastSmallBank17.Geometry
import Borcea.FastSmallBank17.Proof000
import Borcea.FastSmallBank17.Proof001
import Borcea.FastSmallBank17.Proof002
import Borcea.FastSmallBank17.Proof003
import Borcea.SumFastSmallBank17.Proof004
import Borcea.SumFastSmallBank17.Proof005
import Borcea.SumFastSmallBank17.Proof006
import Borcea.SumFastSmallBank17.Proof007
import Borcea.FastSmallBank17.Proof008

namespace Borcea.LowDegreeCover.SumFastSmallBank17
open Borcea.LowDegreeCover.FastSmallBank17

open FiniteCells FiniteExclusions
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

theorem bank_ok : bank.test checkLeaf=true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part000_ok,(Bool.and_eq_true_iff.mpr ⟨part001_ok,part002_ok⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨part003_ok,(Bool.and_eq_true_iff.mpr ⟨part004_ok,part005_ok⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part006_ok,(Bool.and_eq_true_iff.mpr ⟨part007_ok,part008_ok⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part009_ok,part010_ok⟩),(Bool.and_eq_true_iff.mpr ⟨part011_ok,part012_ok⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part013_ok,(Bool.and_eq_true_iff.mpr ⟨part014_ok,part015_ok⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨part016_ok,(Bool.and_eq_true_iff.mpr ⟨part017_ok,part018_ok⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part019_ok,(Bool.and_eq_true_iff.mpr ⟨part020_ok,part021_ok⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part022_ok,part023_ok⟩),(Bool.and_eq_true_iff.mpr ⟨part024_ok,part025_ok⟩)⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part026_ok,(Bool.and_eq_true_iff.mpr ⟨part027_ok,part028_ok⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨part029_ok,(Bool.and_eq_true_iff.mpr ⟨part030_ok,part031_ok⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part032_ok,(Bool.and_eq_true_iff.mpr ⟨part033_ok,part034_ok⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part035_ok,part036_ok⟩),(Bool.and_eq_true_iff.mpr ⟨part037_ok,part038_ok⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part039_ok,(Bool.and_eq_true_iff.mpr ⟨part040_ok,part041_ok⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨part042_ok,(Bool.and_eq_true_iff.mpr ⟨part043_ok,part044_ok⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part045_ok,(Bool.and_eq_true_iff.mpr ⟨part046_ok,part047_ok⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part048_ok,part049_ok⟩),(Bool.and_eq_true_iff.mpr ⟨part050_ok,part051_ok⟩)⟩)⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part052_ok,(Bool.and_eq_true_iff.mpr ⟨part053_ok,part054_ok⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨part055_ok,(Bool.and_eq_true_iff.mpr ⟨part056_ok,part057_ok⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part058_ok,(Bool.and_eq_true_iff.mpr ⟨part059_ok,part060_ok⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part061_ok,part062_ok⟩),(Bool.and_eq_true_iff.mpr ⟨part063_ok,part064_ok⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part065_ok,(Bool.and_eq_true_iff.mpr ⟨part066_ok,part067_ok⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨part068_ok,(Bool.and_eq_true_iff.mpr ⟨part069_ok,part070_ok⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part071_ok,(Bool.and_eq_true_iff.mpr ⟨part072_ok,part073_ok⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part074_ok,part075_ok⟩),(Bool.and_eq_true_iff.mpr ⟨part076_ok,part077_ok⟩)⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part078_ok,(Bool.and_eq_true_iff.mpr ⟨part079_ok,part080_ok⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨part081_ok,(Bool.and_eq_true_iff.mpr ⟨part082_ok,part083_ok⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part084_ok,(Bool.and_eq_true_iff.mpr ⟨part085_ok,part086_ok⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part087_ok,part088_ok⟩),(Bool.and_eq_true_iff.mpr ⟨part089_ok,part090_ok⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part091_ok,(Bool.and_eq_true_iff.mpr ⟨part092_ok,part093_ok⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨part094_ok,(Bool.and_eq_true_iff.mpr ⟨part095_ok,part096_ok⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part097_ok,(Bool.and_eq_true_iff.mpr ⟨part098_ok,part099_ok⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨part100_ok,part101_ok⟩),(Bool.and_eq_true_iff.mpr ⟨part102_ok,part103_ok⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem covered : SmallCovered 16 inner := by
  have same : domain.val=inner := by decide +kernel
  exact same ▸ resolve bank_ok tree domain geometry

theorem degreeBound {p : ℝ} (hp : 17/10≤p) : DegreeBound 17 p := covered.degreeBound (by decide) (by decide) hp

end Borcea.LowDegreeCover.SumFastSmallBank17
