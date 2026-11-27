import Borcea.EndpointMiddleAdjointPrice

namespace Borcea
open BorceaVariance MeasureTheory Set

/-- On a positive-drift time cell the exponential majorant retains the
linear drift accumulated up to the left endpoint of the cell. -/
theorem markedGaussianAdjoint_reciprocal (M Q : ℂ) (hM : 0≤M.re) (hQ : 0<Q.re)
    {l t : ℝ} (hl : 0≤l) (ht : l≤t) (hd : 0<M.re+l*Q.re) :
    ‖markedGaussianAdjoint M Q t‖ ≤ 1/(M.re+l*Q.re) := by
  let d := M.re+l*Q.re
  have hd' : -d<0 := neg_lt_zero.mpr hd
  have hint := integral_exp_mul_Ioi hd' 0
  simp only [mul_zero,Real.exp_zero,neg_div_neg_eq] at hint
  rw [markedGaussianAdjoint_translate M Q hM hQ (hl.trans ht),←hint]
  apply norm_integral_le_of_norm_le (integrableOn_exp_mul_Ioi hd' 0)
  apply ae_restrict_of_forall_mem measurableSet_Ioi
  intro u hu
  rw [Complex.norm_exp,Real.exp_le_exp]
  simp only [markedGaussianPhase,Complex.neg_re,Complex.add_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  dsimp only [d]
  nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr ht) hQ.le) hu.le,
    mul_nonneg (sq_nonneg u) hQ.le]

/-- The two time-dependent estimates used by the archived Gaussian-adjoint
checker, expressed before standardizing the reciprocal second moment. -/
theorem markedGaussianAdjoint_cell_weight (M Q : ℂ) {W l t : ℝ} (hM : 0≤M.re)
    (hQ : 0<Q.re) (hl : 0≤l) (ht : l≤t) (hd : 0<M.re+l*Q.re) :
    let b := min (Real.sqrt (Real.pi/(Q.re/2))/2) (1/(M.re+l*Q.re))
    (Real.sqrt W+‖M‖)*‖markedGaussianAdjoint M Q t‖ ≤
      min ((Real.sqrt W+‖M‖)*b) (Real.sqrt W*b+1+‖Q‖/Q.re) := by
  intro b
  have hb : ‖markedGaussianAdjoint M Q t‖≤b := le_min
    (markedGaussianAdjoint_mass M Q hM hQ (hl.trans ht))
    (markedGaussianAdjoint_reciprocal M Q hM hQ hl ht hd)
  apply le_min (mul_le_mul_of_nonneg_left hb (add_nonneg (Real.sqrt_nonneg W) (norm_nonneg M)))
  have hDrift := markedGaussianAdjoint_drift M Q hM hQ (hl.trans ht)
  linarith only [hDrift,mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg W)]

/-- Exact second time moments of a finite partition convert upper bounds on
the deleted product and the adjoint into a finite scalar sum. -/
theorem middle_adjoint_cubic_quadrature (F : ℝ → ℝ) (hc : Continuous F)
    {L : ℕ} (x U : ℕ → ℝ) (x0 : x 0=0) (x1 : x L=1)
    (hx : ∀ j<L, x j≤x (j+1)) (hcell : ∀ j<L, ∀ t∈Icc (x j) (x (j+1)), F t≤U j) :
    (∫t in (0:ℝ)..1,t^2*F t) ≤ ∑j∈Finset.range L, (x (j+1)^3-x j^3)/3*U j := by
  let H := fun t : ℝ => t^2*F t
  have hH : Continuous H := (continuous_id.pow 2).mul hc
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ:=volume) (a:=x) (n:=L)
    (fun j _ => hH.intervalIntegrable (x j) (x (j+1)))
  rw [x0,x1] at hsum
  change (∫t in (0:ℝ)..1,H t)≤_
  rw [←hsum]
  apply Finset.sum_le_sum
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have h := intervalIntegral.integral_mono_on (μ:=volume) (hx j hj')
    (hH.intervalIntegrable (x j) (x (j+1)))
    (((continuous_id.pow 2).mul_const (U j)).intervalIntegrable (x j) (x (j+1)))
    (fun t ht => mul_le_mul_of_nonneg_left (hcell j hj' t ht) (sq_nonneg t))
  simpa only [Pi.pow_apply,id_eq,intervalIntegral.integral_mul_const,integral_pow,Nat.reduceAdd,
    Nat.cast_ofNat,show (2:ℝ)+1=3 by norm_num] using h

/-- A finite adjoint row excludes an actual marked-root violation. Each
cell supplies an omitted-product price and a normalized kernel price. -/
theorem EndpointViolation.marked_adjoint_finite_row {m L : ℕ}
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (x D B : ℕ → ℝ) (x0 : x 0=0) (x1 : x L=1) (hx : ∀j<L, x j≤x (j+1))
    {W Z H : ℝ} :
    let q := reciprocalFamily a ζ
    let M := ∑j,(a:ℂ)*q j
    let Q := ∑j,((a:ℂ)*q j)^2
    let K := markedGaussianAdjoint M Q
    let V := Real.sqrt W+‖M‖
    Z≤V*‖K 0‖ → V*‖K 1‖≤H →
    (∀j<L, ∀t∈Icc (x j) (x (j+1)), directMajorant q a t≤D j) →
    (∀j<L, ∀t∈Icc (x j) (x (j+1)), V*‖K t‖≤B j) →
    H*‖originProduct q a 1‖ + V*‖jointProduct (fun k => z (i.succAbove k)) q‖/((m:ℝ)+1)
      +a^3*(∑j∈Finset.range L,(x (j+1)^3-x j^3)/3*(D j*B j)) < Z → False := by
  intro q M Q K V hz hh hd hb price
  have hv : 0≤V := add_nonneg (Real.sqrt_nonneg W) (norm_nonneg M)
  have hk : Continuous K := continuous_iff_continuousAt.mpr fun t =>
    (markedGaussianAdjoint_deriv M Q t).continuousAt
  let F := fun t : ℝ => V*(directMajorant q a t*‖K t‖)
  have hF : Continuous F := by dsimp only [F]; unfold directMajorant; fun_prop
  have hquad := middle_adjoint_cubic_quadrature F hF x (fun j => D j*B j) x0 x1 hx (by
    intro j hj t ht
    have hn : 0≤directMajorant q a t := by unfold directMajorant; positivity
    have h := mul_le_mul (hd j hj t ht) (hb j hj t ht) (mul_nonneg hv (norm_nonneg _))
      (hn.trans (hd j hj t ht))
    dsimp only [F]; linarith only [h])
  have heq : (∫t in (0:ℝ)..1,t^2*F t) =
      V*(∫t in (0:ℝ)..1,t^2*directMajorant q a t*‖K t‖) := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _; dsimp only [F]; ring
  rw [heq] at hquad
  have h := v.marked_gaussian_adjoint_necessary ζ hζ
  change ‖K 0‖ ≤ ‖originProduct q a 1‖*‖K 1‖ + ‖jointProduct (fun k => z (i.succAbove k)) q‖/((m:ℝ)+1)
    + a^3*(∫t in (0:ℝ)..1,t^2*directMajorant q a t*‖K t‖) at h
  rw [mul_div_assoc] at price
  nlinarith only [price,hz,mul_le_mul_of_nonneg_left h hv,
    mul_le_mul_of_nonneg_right hh (norm_nonneg (originProduct q a 1)),
    mul_le_mul_of_nonneg_left hquad (pow_nonneg v.radius_pos.le 3)]

end Borcea
