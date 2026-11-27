import Borcea.EndpointInterior300Certificates

namespace Borcea.ScaledDrift.InnerModerate
open BorceaVariance Interior300

def endpointCap (l : ℚ) : ℚ := if 3/10≤l then 23/1000 else 29/1000
def determinant (l : ℚ) : ℚ := if 3/10≤l then 16 else 13

def tailWeight (b : Box) (j l A : ℚ) : ℚ :=
  let c := 1-2*b.imag
  let d := 1/(b.lo+c*l*b.root)
  min (endWeight b j A) (1+d+d^2+1/(c+j/(2*(1+A))))

def Direct (b : Box) (l : ℚ) : Prop :=
  endpointCap l + 578/1000/determinant l + sumPrice (dirPanel b)+1/100<1

def Adjoint (b : Box) (j l A Z : ℚ) : Prop :=
  endpointCap l * tailWeight b j l A + 638/1000/determinant l +
    sumPrice (adjPanel b) + A*weakTail b*angularWeight b < Z

instance (b : Box) (l : ℚ) : Decidable (Direct b l) := by unfold Direct;infer_instance
instance (b : Box) (j l A Z : ℚ) : Decidable (Adjoint b j l A Z) := by unfold Adjoint;infer_instance

def Mass (g C Z : ℚ) : Prop := ∀ (M Q : ℂ) {W : ℝ}, 0<W → 0≤M.re →
    (g:ℝ)*Real.sqrt W≤M.re → (1-2*(C:ℝ))*W≤Q.re → ‖Q‖≤W →
    (Z:ℝ)≤(Real.sqrt W+‖M‖)*‖markedGaussianAdjoint M Q 0‖

theorem mass_of_sector {g C Z v d b T : ℚ} (ok : GaussOK g C Z v d b T) : Mass g C Z :=
  fun M Q _ wp rp gr cq cn => gaussOK_sound M Q ok wp rp gr cq cn

end Borcea.ScaledDrift.InnerModerate
