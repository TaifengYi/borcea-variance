import Borcea.EndpointSignedCubic
import Borcea.EndpointMiddleDrift300

namespace Borcea
open MeasureTheory Set BorceaVariance

private theorem log_resolvent_integral {z : ℂ} (hz : ‖z‖<1) :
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

/-- Interpolating the logarithm at the endpoint and its derivative at zero
keeps the cubic error zero at both ends of the segment. -/
theorem log_segment_quadratic_interpolation {z : ℂ} (hz : ‖z‖<1) {t : ℝ}
    (ht : 0≤t) (ht1 : t≤1) :
    Real.log ‖1-(t:ℂ)*z‖ ≤ t^2*Real.log ‖1-z‖ - t*(1-t)*z.re +
      t^2*(1-t)*‖z‖^3/(3*(1-‖z‖)^2) := by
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
  have hf := log_resolvent_integral (htz.trans_lt hz)
  have hg := log_resolvent_integral hz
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
  have normInv (w : ℂ) (hw : ‖w‖≤‖z‖) (x : ℝ) (hx : x∈Icc (0:ℝ) 1) :
      ‖(1-(x:ℂ)*w)⁻¹‖≤(1-‖z‖)⁻¹ := by
    have he := Complex.norm_one_add_mul_inv_le hx (z:=-w) (by simpa using hw.trans_lt hz)
    simp only [mul_neg,←sub_eq_add_neg,norm_neg] at he
    exact he.trans (inv_anti₀ (sub_pos.mpr hz) (sub_le_sub_left hw 1))
  have hJnorm : ‖J‖ ≤ (1-‖z‖)⁻¹^2/3 := by
    have he := intervalIntegral.norm_integral_le_of_norm_le (μ:=volume) zero_le_one
      (f:=fun x : ℝ => (x:ℂ)^2*U x*V x) (g:=fun x : ℝ => x^2*((1-‖z‖)⁻¹)^2)
      (Filter.Eventually.of_forall (fun x hx => by
        rw [norm_mul,norm_mul,norm_pow,Complex.norm_of_nonneg hx.1.le]
        dsimp only [U,V]
        calc _ ≤ x^2*(1-‖z‖)⁻¹*(1-‖z‖)⁻¹ := mul_le_mul
                  (mul_le_mul_of_nonneg_left (normInv _ htz x ⟨hx.1.le,hx.2⟩) (sq_nonneg _))
                  (normInv _ le_rfl x ⟨hx.1.le,hx.2⟩) (norm_nonneg _) (by positivity [sub_pos.mpr hz])
             _ = _ := by ring))
      ((by fun_prop : Continuous (fun x : ℝ => x^2*((1-‖z‖)⁻¹)^2)).intervalIntegrable _ _)
    rw [intervalIntegral.integral_mul_const,integral_pow] at he
    norm_num at he
    exact he.trans_eq (by rw [inv_pow]; ring)
  have hR := (Complex.re_le_norm _).trans_eq (congrArg (fun x : ℂ => ‖x‖) hid)
  rw [norm_mul,norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_of_nonneg ht,
    ←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_of_nonneg (sub_nonneg.mpr ht1)] at hR
  have hab := hR.trans (mul_le_mul_of_nonneg_left hJnorm
    (by positivity [sub_nonneg.mpr ht1] : 0≤t^2*(1-t)*‖z‖^3))
  simp only [Complex.add_re,Complex.sub_re,Complex.log_re,←Complex.ofReal_pow,←Complex.ofReal_mul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hab
  have hpos : 1-‖z‖≠0 := ne_of_gt (sub_pos.mpr hz)
  have heq : t^2*(1-t)*‖z‖^3*((1-‖z‖)⁻¹^2/3) = t^2*(1-t)*‖z‖^3/(3*(1-‖z‖)^2) := by field_simp
  simp only [Complex.ofReal_one] at hab
  rw [heq] at hab
  linarith only [hab]


/-- For subunit marks, the terminal derivative bounds the quadratic coefficient
in every deleted product throughout the integration segment. -/
theorem direct_majorant_log_interpolation {m : ℕ} (hm : 0<m) (q : Fin m→ℂ) (hq : ∀ j,‖q j‖≤1)
    {a t C L p : ℝ} (ha : 0≤a) (ha1 : a<1) (ht : 0≤t) (ht1 : t≤1)
    (hC : a≤C*(3*(1-a)^2)) (hC0 : 0≤C)
    (hL : Real.log ‖originProduct q a 1‖ ≤ -L)
    (hp : p*a*secondMoment q≤(mean q).re) :
    let Y := (m:ℝ)*a^2*secondMoment q
    a^2*directMajorant q a t ≤ Y/(1-a)*
      Real.exp (-L*t^2-Y*t*(1-t)*(p-C*t)) := by
  let f (u : ℝ) (j : Fin m) := (1:ℂ)-(u:ℂ)*((a:ℂ)*q j)
  let W := (m:ℝ)*secondMoment q
  have hmpos : 0<(m:ℝ) := by exact_mod_cast hm
  have hw : ∑ j, ‖q j‖^2=W := sum_sq_eq_card_mul_secondMoment hm q
  have hW : 0≤W := hw ▸ Finset.sum_nonneg (fun j _ => sq_nonneg ‖q j‖)
  have hqa j : ‖(a:ℂ)*q j‖≤a := by rw [norm_mul,Complex.norm_of_nonneg ha]; exact mul_le_of_le_one_right ha (hq j)
  have hfactor (u : ℝ) (hu : 0≤u) (hu1 : u≤1) (j : Fin m) : 1-a≤‖f u j‖ := by
    have hn := norm_sub_norm_le (1:ℂ) ((u:ℂ)*((a:ℂ)*q j))
    rw [norm_one,norm_mul,Complex.norm_of_nonneg hu] at hn
    exact (sub_le_sub_left ((mul_le_of_le_one_left (norm_nonneg _) hu1).trans (hqa j)) 1).trans hn
  have prod (u : ℝ) : originProduct q a u = ∏ j,f u j := by
    apply Finset.prod_congr rfl
    intro j _; dsimp [f]; ring
  have hlogs (u : ℝ) (hu : 0≤u) (hu1 : u≤1) :
      Real.log ‖originProduct q a u‖ = ∑ j,Real.log ‖f u j‖ := by
    rw [prod,norm_prod,Real.log_prod (fun j _ => ne_of_gt ((sub_pos.mpr ha1).trans_le (hfactor u hu hu1 j)))]
  have atom j : Real.log ‖f t j‖ ≤ t^2*Real.log ‖f 1 j‖ - (t*(1-t)*a)*(q j).re +
      (t^2*(1-t)*a^2*C)*‖q j‖^2 := by
    have h := log_segment_quadratic_interpolation ((hqa j).trans_lt ha1) ht ht1
    have hpos : 0<1-‖(a:ℂ)*q j‖ := sub_pos.mpr ((hqa j).trans_lt ha1)
    have hden : 3*(1-a)^2≤3*(1-‖(a:ℂ)*q j‖)^2 := by
      nlinarith only [pow_le_pow_left₀ (sub_nonneg.mpr ha1.le) (sub_le_sub_left (hqa j) 1) 2]
    have h3 : ‖(a:ℂ)*q j‖^3 ≤ a^2*‖q j‖^2*(C*(3*(1-‖(a:ℂ)*q j‖)^2)) := by
      rw [pow_succ,norm_mul,Complex.norm_of_nonneg ha,mul_pow]
      calc _ ≤ a^2*‖q j‖^2*a := by
                 nlinarith only [mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ha (hq j)) (mul_nonneg (sq_nonneg a) (sq_nonneg ‖q j‖))]
           _ ≤ _ := by
             simpa only [norm_mul,Complex.norm_of_nonneg ha] using
               mul_le_mul_of_nonneg_left (hC.trans (mul_le_mul_of_nonneg_left hden hC0)) (mul_nonneg (sq_nonneg a) (sq_nonneg ‖q j‖))
    have herr : t^2*(1-t)*‖(a:ℂ)*q j‖^3/(3*(1-‖(a:ℂ)*q j‖)^2)≤(t^2*(1-t)*a^2*C)*‖q j‖^2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left h3 (mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht1))]
    dsimp only [f]
    simp only [Complex.ofReal_one,one_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h ⊢
    linarith only [h,herr]
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => atom j)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,hw,←hlogs 1 zero_le_one le_rfl,←hlogs t ht ht1] at hsum
  have hre : p*a*W≤∑ j,(q j).re := by
    change p*a*secondMoment q ≤ (∑ j,(q j).re)/(m:ℝ) at hp
    dsimp only [W]; linarith only [(le_div_iff₀ hmpos).mp hp]
  have hlog : Real.log ‖originProduct q a t‖ ≤ -L*t^2-(a^2*W)*t*(1-t)*(p-C*t) := by
    nlinarith only [hsum,mul_le_mul_of_nonneg_left hL (sq_nonneg t),
      mul_le_mul_of_nonneg_left hre (mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht1)) ha)]
  have hpF : 0<‖originProduct q a t‖ := by
    rw [prod,norm_prod]; exact Finset.prod_pos (fun j _ => (sub_pos.mpr ha1).trans_le (hfactor t ht ht1 j))
  have hprod := (Real.log_le_iff_le_exp hpF).mp hlog
  have hmaj : directMajorant q a t ≤ W*(‖originProduct q a t‖/(1-a)) := by
    unfold directMajorant
    have hf (j : Fin m) : 1-(a:ℂ)*(t:ℂ)*q j = f t j := by dsimp [f]; ring
    simp only [hf]
    rw [←hw,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [le_div_iff₀ (sub_pos.mpr ha1),prod,norm_prod,
      ←Finset.mul_prod_erase Finset.univ (fun k => ‖f t k‖) (Finset.mem_univ j)]
    nlinarith only [mul_le_mul_of_nonneg_left (hfactor t ht ht1 j)
      (Finset.prod_nonneg (s:=Finset.univ.erase j) (fun k _ => norm_nonneg (f t k)))]
  dsimp only
  have hfin := mul_le_mul_of_nonneg_left (hmaj.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hprod (sub_nonneg.mpr ha1.le)) hW)) (sq_nonneg a)
  apply hfin.trans_eq
  rw [show a^2*W=(m:ℝ)*a^2*secondMoment q by dsimp only [W]; ring]
  dsimp only [W]
  ring

end Borcea
