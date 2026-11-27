import Borcea.EndpointOuterPadeGrid
import Borcea.EndpointMiddleAdjointCells

namespace Borcea.OuterPade
open BorceaVariance

def WeightFits (b : Box) (v : Constants) : Prop :=
  0<(curve b:ℝ) ∧ 0<(v.rootU:ℝ) ∧ 0≤(v.rootL:ℝ) ∧ 0≤(v.gauss:ℝ) ∧
    (22/7:ℝ)≤2*(curve b:ℝ)*(v.gauss:ℝ)^2

theorem weight_upper (b : Box) (v : Constants) (wf : WeightFits b v) {N : ℝ}
    (N0 : 0<N) (M Q : ℂ) (Mp : 0≤M.re) (Qr : (curve b:ℝ)*N≤Q.re) (Qn : ‖Q‖≤N)
    {t : ℝ} (tp : 0≤t) (l : ℚ)
    (rate : (den b v l:ℝ)*Real.sqrt N≤M.re+t*Q.re) :
    (Real.sqrt N+‖M‖)*‖markedGaussianAdjoint M Q t‖≤(weight b v l:ℝ) := by
  obtain ⟨cp,ru,rl,gp,cost⟩ := wf
  have qp : 0<Q.re := (mul_pos cp N0).trans_le Qr
  have mass := markedGaussianAdjoint_mass M Q Mp qp tp
  have drift := markedGaussianAdjoint_drift M Q Mp qp tp
  have frac : ‖Q‖/Q.re≤1/(curve b:ℝ) := by
    rw [div_le_div_iff₀ qp cp]
    nlinarith only [mul_le_mul_of_nonneg_left Qn cp.le,Qr]
  have sqcap : Real.sqrt N*Real.sqrt (Real.pi/(Q.re/2))≤2*(v.gauss:ℝ) := by
    rw [←Real.sqrt_mul N0.le]
    apply (Real.sqrt_le_left (by positivity)).mpr
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    have pi : Real.pi≤22/7 := by linarith only [Real.pi_lt_d4]
    nlinarith only [mul_le_mul_of_nonneg_left (pi.trans cost) N0.le,
      mul_le_mul_of_nonneg_right Qr (sq_nonneg (v.gauss:ℝ))]
  have first : Real.sqrt N*‖markedGaussianAdjoint M Q t‖≤(v.gauss:ℝ) := by
    nlinarith only [mul_le_mul_of_nonneg_left mass (Real.sqrt_nonneg N),sqcap]
  have cap (x : ℝ) (hx : Real.sqrt N*‖markedGaussianAdjoint M Q t‖≤x) :
      (Real.sqrt N+‖M‖)*‖markedGaussianAdjoint M Q t‖≤1+1/(curve b:ℝ)+x := by
    linarith only [drift,frac,hx]
  have hi : (Real.sqrt N+‖M‖)*‖markedGaussianAdjoint M Q t‖≤(maxWeight b v:ℝ) := by
    dsimp only [maxWeight];push_cast;exact cap _ first
  dsimp only [weight]
  split_ifs with p
  · rw [Rat.cast_min]
    apply le_min hi
    have dp := Rat.cast_pos (K:=ℝ) |>.mpr p
    have md : 0<M.re+t*Q.re := (mul_pos dp (Real.sqrt_pos.mpr N0)).trans_le rate
    have h := markedGaussianAdjoint_reciprocal M Q Mp qp tp le_rfl md
    have hh : Real.sqrt N*‖markedGaussianAdjoint M Q t‖≤1/(den b v l:ℝ) := by
      apply (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg N)).trans
      rw [←mul_div_assoc,div_le_div_iff₀ md dp]
      linarith only [rate]
    push_cast
    exact cap _ hh
  · exact hi

theorem weight_le_max (b : Box) (v : Constants) (l : ℚ) : weight b v l≤maxWeight b v := by
  unfold weight
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

theorem weight_zero_time (b : Box) (v : Constants) (wf : WeightFits b v)
    {N : ℝ} (N0 : 0<N) (M Q : ℂ) (Mp : 0≤M.re) (Qr : (curve b:ℝ)*N≤Q.re)
    (Qn : ‖Q‖≤N) {t : ℝ} (tp : 0≤t)
    (r : (den b v 0:ℝ)*Real.sqrt N≤M.re+t*Q.re) :
    (Real.sqrt N+‖M‖)*‖markedGaussianAdjoint M Q t‖≤(maxWeight b v:ℝ) :=
  (weight_upper b v wf N0 M Q Mp Qr Qn tp 0 r).trans (Rat.cast_le.mpr (weight_le_max b v 0))

end Borcea.OuterPade
