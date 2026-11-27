import Borcea.EndpointOuterShapeAnalytic
import Borcea.EndpointOuterShapeDrift300
import Borcea.EndpointMiddleAdjointSignedCells
import Borcea.EndpointSmallMassSound

namespace Borcea.EndpointShape
open BorceaVariance MeasureTheory Set

/-- Dimensionless Gaussian nodes. Two long cells enclose the far tail. -/
def node (j : ℕ) : ℚ := if j≤64 then j/8 else if j=65 then 12 else 64

def area (p j : ℕ) : ℚ := ((node (j+1))^(p+1)-(node j)^(p+1))/(p+1)

/-- The final cell of integration can stop anywhere between two grid
nodes. This keeps the quadrature uniform in the degree and marked radius. -/
theorem truncated_quadrature (p : ℕ) (F : ℝ→ℝ) (hc : Continuous F)
    (B : ℕ→ℚ) {T : ℝ} (ht : 0≤T) (hu : T≤64)
    (hB : ∀j<66,0≤B j) (hcell : ∀j<66,∀x:ℝ,(node j:ℝ)≤x →
      x≤(node (j+1):ℝ) → x≤T → F x≤B j) :
    (∫x in (0:ℝ)..T,x^p*F x) ≤ ((∑j∈Finset.range 66,area p j*B j:ℚ):ℝ) := by
  let y (j:ℕ) := min T (node j:ℝ)
  have order (j : ℕ) (hj : j<66) : (node j:ℝ)≤node (j+1) := by
    have tab : ∀ j : Fin 66,node j≤node (j+1:ℕ) := by decide +kernel
    exact_mod_cast tab ⟨j,hj⟩
  have non (j : ℕ) : (0:ℝ)≤node j := by unfold node;split_ifs <;> positivity
  have cont : Continuous (fun x : ℝ=>x^p*F x) := (continuous_id.pow p).mul hc
  have sum := intervalIntegral.sum_integral_adjacent_intervals (μ:=volume) (a:=y) (n:=66)
    (fun j _=>cont.intervalIntegrable (y j) (y (j+1)))
  have y0 : y 0=0 := by dsimp [y,node];simp [ht]
  have y1 : y 66=T := by norm_num [y,node];exact hu
  rw [y0,y1] at sum
  rw [←sum,Rat.cast_sum]
  apply Finset.sum_le_sum
  intro j hj
  have j66 := Finset.mem_range.mp hj
  have step := order j j66
  have B0 := Rat.cast_nonneg (K:=ℝ) |>.mpr (hB j j66)
  have A0 : (0:ℝ)≤area p j := by
    dsimp only [area];push_cast
    exact div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (non j) step _)) (by positivity)
  by_cases stop : T≤(node j:ℝ)
  · dsimp only [y]
    rw [min_eq_left stop,min_eq_left (stop.trans step),intervalIntegral.integral_same,Rat.cast_mul]
    exact mul_nonneg A0 B0
  have lj : y j=(node j:ℝ) := min_eq_right (le_of_not_ge stop)
  have uy : y (j+1)≤(node (j+1):ℝ) := min_le_right _ _
  have uyT : y (j+1)≤T := min_le_left _ _
  have lo : (node j:ℝ)≤y (j+1) := le_min (le_of_not_ge stop) step
  have up0 := (non j).trans lo
  rw [lj]
  have I := intervalIntegral.integral_mono_on (μ:=volume) lo (cont.intervalIntegrable _ _)
    (((continuous_id.pow p).mul_const (B j:ℝ)).intervalIntegrable _ _)
    (fun x hx=> mul_le_mul_of_nonneg_left (hcell j j66 x hx.1 (hx.2.trans uy) (hx.2.trans uyT))
       (pow_nonneg ((non j).trans hx.1) p))
  simp only [Pi.pow_apply,id_eq,intervalIntegral.integral_mul_const,integral_pow] at I
  apply I.trans
  rw [Rat.cast_mul];apply mul_le_mul_of_nonneg_right _ B0
  dsimp only [area];push_cast
  exact div_le_div_of_nonneg_right (sub_le_sub_right (pow_le_pow_left₀ up0 uy (p+1)) _)
    (by positivity)

/-- Scale the initial segment by the square root of m*a. -/
theorem scaled_integral (p : ℕ) (F : ℝ→ℝ) {S : ℝ} (hS : S≠0) (T : ℝ) :
    S^(p+1)*(∫t in (0:ℝ)..T,t^p*F t) =
      ∫x in (0:ℝ)..S*T,x^p*F (x/S) := by
  have scale := intervalIntegral.smul_integral_comp_mul_left (a:=(0:ℝ)) (b:=T)
    (fun x : ℝ=>x^p*F (x/S)) S
  simp only [mul_zero,smul_eq_mul,mul_div_cancel_left₀ _ hS,mul_pow] at scale
  rw [←scale,←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  ring

end Borcea.EndpointShape
