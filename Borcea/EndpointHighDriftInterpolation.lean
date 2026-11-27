import Borcea.EndpointSignedCubic
import Borcea.EndpointMiddleDrift300

namespace Borcea.HighDrift
open MeasureTheory Set BorceaVariance

private theorem high_log_resolvent {z : ℂ} (hz : ‖z‖<1) :
    Complex.log (1-z)+z = -z^2 * ∫ x in (0:ℝ)..1, (x:ℂ)*(1-(x:ℂ)*z)⁻¹ := by
  have hne (x : ℝ) (hx : x∈Icc (0:ℝ) 1) : 1-(x:ℂ)*z ≠ 0 := by
    have h : ‖(x:ℂ)*z‖<1 := by
      rw [norm_mul,Complex.norm_of_nonneg hx.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hx.2).trans_lt hz
    exact sub_ne_zero.mpr (by intro he; rw [←he,norm_one] at h; linarith)
  have hi : IntervalIntegrable (fun x : ℝ => (1-(x:ℂ)*z)⁻¹) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact ContinuousOn.inv₀ (by fun_prop) hne
  have h := Complex.log_eq_integral (Complex.mem_slitPlane_of_norm_lt_one (z:=-z) (by simpa using hz))
  simp only [Complex.real_smul, mul_neg, ←sub_eq_add_neg] at h
  rw [h]
  have hI : (∫ x in (0:ℝ)..1, ((1:ℂ)-(1-(x:ℂ)*z)⁻¹)) =
      -z * ∫ x in (0:ℝ)..1, (x:ℂ)*(1-(x:ℂ)*z)⁻¹ := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    field_simp [hne x hx]
    ring
  rw [intervalIntegral.integral_sub intervalIntegrable_const hi,intervalIntegral.integral_const] at hI
  norm_num at hI
  linear_combination z*hI

/-- A polynomial upper bound for the reciprocal of a linear factor on [0,1]. -/
private theorem inv_polynomial {H x : ℝ} (hH : 0≤H) (hH1 : H<1)
    (hx : 0≤x) (hx1 : x≤1) :
    (1-x*H)⁻¹ ≤ 1+H*x+(H^2/(1-H))*x^2 := by
  have hp := (mul_le_of_le_one_left hH hx1).trans_lt hH1
  have Q : (1-x*H)⁻¹ = 1+H*x+(H*x)^2/(1-x*H) := by
    field_simp [ne_of_gt (sub_pos.mpr hp)]; ring
  rw [Q]
  apply add_le_add_right
  rw [div_mul_eq_mul_div,mul_pow]
  exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg H) (sq_nonneg x))
    (sub_pos.mpr hH1) (sub_le_sub_left (mul_le_of_le_one_left hH hx1) 1)

noncomputable def interpPrice (A B : ℝ) : ℝ :=
  let V := A^2/(1-A)
  let W := B^2/(1-B)
  1/3+(A+B)/4+(A*B+V+W)/5+(A*W+B*V)/6+V*W/7

private theorem interp_integral (A B : ℝ) :
    (∫x in (0:ℝ)..1,x^2*((1+A*x)+(A^2/(1-A))*x^2)*((1+B*x)+(B^2/(1-B))*x^2)) = interpPrice A B := by
  let V := A^2/(1-A)
  let W := B^2/(1-B)
  change (∫x in (0:ℝ)..1,x^2*(1+A*x+V*x^2)*(1+B*x+W*x^2))=_
  calc
    _ = ∫x in (0:ℝ)..1, x^2+(A+B)*x^3+(A*B+V+W)*x^4+(A*W+B*V)*x^5+(V*W)*x^6 := by
      apply intervalIntegral.integral_congr
      intro x _; ring
    _ = _ := by
      repeat' rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop)]
      simp only [intervalIntegral.integral_const_mul,integral_pow]
      norm_num [interpPrice,V,W]
      <;> ring

/-- The endpoint and first logarithmic derivative control the log modulus along a radius. -/
theorem log_segment {z : ℂ} {R t : ℝ} (hcap : ‖z‖≤R) (hR1 : R<1)
    (ht : 0≤t) (ht1 : t≤1) :
    Real.log ‖1-(t:ℂ)*z‖ ≤ t^2*Real.log ‖1-z‖-t*(1-t)*z.re+
      t^2*(1-t)*‖z‖^3*interpPrice (t*R) R := by
  have hz := hcap.trans_lt hR1
  let U (x : ℝ) := (1-(x:ℂ)*((t:ℂ)*z))⁻¹
  let V (x : ℝ) := (1-(x:ℂ)*z)⁻¹
  have htz : ‖(t:ℂ)*z‖≤‖z‖ := by rw [norm_mul,Complex.norm_of_nonneg ht]; exact mul_le_of_le_one_left (norm_nonneg _) ht1
  have hne (w : ℂ) (hw : ‖w‖<1) (x : ℝ) (hx : x∈Icc (0:ℝ) 1) : 1-(x:ℂ)*w≠0 := by
    have h : ‖(x:ℂ)*w‖<1 := by
      rw [norm_mul,Complex.norm_of_nonneg hx.1]; exact (mul_le_of_le_one_left (norm_nonneg _) hx.2).trans_lt hw
    exact sub_ne_zero.mpr (by intro he; rw [←he,norm_one] at h; linarith)
  have hInt (w : ℂ) (hw : ‖w‖<1) :
      IntervalIntegrable (fun x : ℝ => (x:ℂ)*(1-(x:ℂ)*w)⁻¹) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact ContinuousOn.mul (by fun_prop) (ContinuousOn.inv₀ (by fun_prop) (hne w hw))
  have hf := high_log_resolvent (htz.trans_lt hz)
  have hg := high_log_resolvent hz
  let J := ∫ x in (0:ℝ)..1, (x:ℂ)^2 * U x * V x
  have hJ : (∫ x in (0:ℝ)..1,(x:ℂ)*V x) - (∫ x in (0:ℝ)..1,(x:ℂ)*U x) = (1-(t:ℂ))*z*J := by
    dsimp only [J]
    rw [←intervalIntegral.integral_sub (hInt z hz) (hInt _ (htz.trans_lt hz)),←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    dsimp only [U,V]
    generalize hA : 1-(x:ℂ)*z=A
    generalize hB : 1-(x:ℂ)*((t:ℂ)*z)=B
    have hA0 : A≠0 := hA ▸ hne z hz x hx
    have hB0 : B≠0 := hB ▸ hne _ (htz.trans_lt hz) x hx
    field_simp [hA0,hB0]
    rw [←hA,←hB]
    ring
  have hid : Complex.log (1-(t:ℂ)*z) - (t:ℂ)^2*Complex.log (1-z) +
      (t:ℂ)*(1-(t:ℂ))*z = (t:ℂ)^2*(1-(t:ℂ))*z^3*J := by
    change Complex.log _+_ = _*∫ x in (0:ℝ)..1, (x:ℂ)*U x at hf
    change Complex.log _+_ = _*∫ x in (0:ℝ)..1, (x:ℂ)*V x at hg
    linear_combination hf - (t:ℂ)^2*hg + (t:ℂ)^2*z^2*hJ
  have hR0 := (norm_nonneg z).trans hcap
  have oneInv (w : ℂ) {H : ℝ} (hw : ‖w‖≤H) (hH1 : H<1) (x : ℝ) (hx : x∈Icc (0:ℝ) 1) :
      ‖(1-(x:ℂ)*w)⁻¹‖ ≤ 1+H*x+(H^2/(1-H))*x^2 := by
    have hH := (norm_nonneg w).trans hw
    have hp := (mul_le_of_le_one_left hH hx.2).trans_lt hH1
    have hlo := norm_sub_norm_le (1:ℂ) ((x:ℂ)*w)
    rw [norm_one,norm_mul,Complex.norm_of_nonneg hx.1] at hlo
    have hd := (sub_le_sub_left (mul_le_mul_of_nonneg_left hw hx.1) 1).trans hlo
    rw [norm_inv]
    exact (inv_anti₀ (sub_pos.mpr hp) hd).trans (inv_polynomial hH hH1 hx.1 hx.2)
  have hA := mul_nonneg ht hR0
  have htZ : ‖(t:ℂ)*z‖≤t*R := by
    rw [norm_mul,Complex.norm_of_nonneg ht];exact mul_le_mul_of_nonneg_left hcap ht
  have hA1 := (mul_le_of_le_one_left hR0 ht1).trans_lt hR1
  have hJnorm : ‖J‖≤ interpPrice (t*R) R := by
    rw [←interp_integral]
    apply intervalIntegral.norm_integral_le_of_norm_le (μ:=volume) zero_le_one _
      ((by fun_prop : Continuous (fun x : ℝ => x^2*(1+(t*R)*x+((t*R)^2/(1-t*R))*x^2)*(1+R*x+(R^2/(1-R))*x^2))).intervalIntegrable _ _)
    filter_upwards [] with x hx
    rw [norm_mul,norm_mul,norm_pow,Complex.norm_of_nonneg hx.1.le]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (oneInv _ htZ hA1 x ⟨hx.1.le,hx.2⟩) (sq_nonneg _))
      (oneInv _ hcap hR1 x ⟨hx.1.le,hx.2⟩) (norm_nonneg _) (mul_nonneg (sq_nonneg x) (add_nonneg (add_nonneg zero_le_one (mul_nonneg hA hx.1.le)) (mul_nonneg (div_nonneg (sq_nonneg _) (sub_nonneg.mpr hA1.le)) (sq_nonneg x))))
  have hRe := (Complex.re_le_norm _).trans_eq (congrArg (fun x : ℂ => ‖x‖) hid)
  rw [norm_mul,norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_of_nonneg ht,
    ←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_of_nonneg (sub_nonneg.mpr ht1)] at hRe
  have hab := hRe.trans (mul_le_mul_of_nonneg_left hJnorm
    (by positivity [sub_nonneg.mpr ht1] : 0≤t^2*(1-t)*‖z‖^3))
  simp only [Complex.add_re,Complex.sub_re,Complex.log_re,←Complex.ofReal_pow,←Complex.ofReal_mul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hab
  simp only [Complex.ofReal_one] at hab
  linarith only [hab]

end Borcea.HighDrift



