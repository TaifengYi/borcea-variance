import Borcea.EndpointSignedModerate
import Borcea.EndpointCompactSplit

namespace Borcea
open BorceaVariance MeasureTheory Set

private theorem short_signed_product {m : ℕ} (q : Fin m → ℂ) (hq : ∀j, ‖q j‖≤1)
    {u W R C : ℝ} (hu : 0≤u) (hu1 : u≤1/4) (hW : ∑j,‖q j‖^2=W)
    (hR : ∑j,(q j).re=R) (hJ : (∑j,(q j).im^2)≤C*W) (hC : 2*C+2*u/3+1/8≤1) :
    ‖∏j,(1-(u:ℂ)*q j)‖≤Real.exp (-R*u) := by
  have hpos : 0<1-u := by linarith
  have hw : 0≤W := hW ▸ Finset.sum_nonneg (fun j _ => sq_nonneg ‖q j‖)
  have he := endpoint_signed_cubic_product q hq hu (by linarith : u<1)
  have hQ : (1-2*C)*W ≤ ∑j,(q j^2).re := by
    have eq (j : Fin m) : (q j^2).re=‖q j‖^2-2*(q j).im^2 := by
      rw [pow_two,Complex.mul_re,Complex.sq_norm,Complex.normSq_apply]; ring
    simp only [eq,Finset.sum_sub_distrib,←Finset.mul_sum,hW]
    nlinarith only [hJ]
  have h₃ : -W ≤ ∑j,(q j^3).re := by
    have h (j : Fin m) : -‖q j‖^2≤(q j^3).re := by
      have h1 := Complex.re_le_norm (-(q j^3))
      rw [Complex.neg_re,norm_neg,norm_pow] at h1
      linarith only [h1,pow_le_pow_of_le_one (norm_nonneg (q j)) (hq j) (by decide : 2≤3)]
    have hh := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => h j)
    simpa only [Finset.sum_neg_distrib,hW] using hh
  have h4 : u^4/(4*(1-u)) ≤ u^2/16 := by
    rw [div_le_iff₀ (by positivity)]
    have h2 := pow_le_pow_left₀ hu hu1 2
    nlinarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg u),mul_le_mul_of_nonneg_left hu1 (sq_nonneg u)]
  have h3 := mul_le_mul_of_nonneg_right hu1 (sq_nonneg u)
  rw [hW,hR] at he
  have hl : Real.log ‖∏j,(1-(u:ℂ)*q j)‖≤-R*u := by
    nlinarith only [he,mul_le_mul_of_nonneg_left hQ (sq_nonneg u),
      mul_le_mul_of_nonneg_left h₃ (pow_nonneg hu 3),mul_le_mul_of_nonneg_right h4 hw,
      mul_le_mul_of_nonneg_right hC (mul_nonneg (sq_nonneg u) hw),mul_nonneg (sq_nonneg u) hw]
  by_cases hz : ‖∏j,(1-(u:ℂ)*q j)‖=0
  · rw [hz]; positivity
  · exact (Real.log_le_iff_le_exp (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))).mp hl

/-- On the initial quarter of the ray the signed second moment preserves
the full real linear drift even with one factor omitted. -/
theorem compact_signed_short_majorant_general {m : ℕ} (q : Fin m → ℂ) (hq : ∀j, ‖q j‖≤1)
    {u W R C : ℝ} (hu : 0≤u) (hu1 : u≤1/4) (hW : ∑j,‖q j‖^2=W)
    (hR : ∑j,(q j).re=R) (hJ : (∑j,(q j).im^2)≤C*W) (hC : 2*C+2*u/3+1/8≤1) :
    directMajorant q u 1 ≤ (4/3)*W*Real.exp (-R*u) := by
  let F (j : Fin m) := ‖1-(u:ℂ)*q j‖
  have hF (j : Fin m) : 3/4 ≤ F j := by
    have huq : ‖(u:ℂ)*q j‖≤u := by rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hu]; exact mul_le_of_le_one_right hu (hq j)
    have he := norm_sub_norm_le (1:ℂ) ((u:ℂ)*q j)
    rw [norm_one] at he
    dsimp only [F]; linarith only [he,huq,hu1]
  have hp := short_signed_product q hq hu hu1 hW hR hJ hC
  rw [norm_prod] at hp
  have hd (j : Fin m) : (∏k ∈ Finset.univ.erase j, F k)≤(4/3)*Real.exp (-R*u) := by
    have hh := Finset.prod_erase_mul Finset.univ F (Finset.mem_univ j)
    change (∏k,F k) ≤ _ at hp
    rw [←hh] at hp
    nlinarith only [hp,mul_le_mul_of_nonneg_left (hF j) (Finset.prod_nonneg (s:=Finset.univ.erase j) (fun k _ => (norm_nonneg _ : 0≤F k)))]
  unfold directMajorant
  simp only [Complex.ofReal_one,mul_one]
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => mul_le_mul_of_nonneg_left (hd j) (sq_nonneg ‖q j‖))
  rw [←Finset.sum_mul,hW] at h
  exact h.trans_eq (by ring)

theorem compact_signed_short_majorant {m : ℕ} (q : Fin m → ℂ) (hq : ∀j, ‖q j‖≤1)
    {u W R : ℝ} (hu : 0≤u) (hu1 : u≤1/4) (hW : ∑j,‖q j‖^2=W)
    (hR : ∑j,(q j).re=R) (hJ : (∑j,(q j).im^2)≤W/4) :
    directMajorant q u 1 ≤ (4/3)*W*Real.exp (-R*u) := by
  apply compact_signed_short_majorant_general q hq hu hu1 hW hR (C:=1/4) (by linarith only [hJ])
  linarith only [hu1]

/-- The early contribution on a fixed physical interval uses the
normalized drift square R²/W. -/
theorem compact_signed_short_integral_general {m : ℕ} (q : Fin m → ℂ) (hq : ∀j, ‖q j‖≤1)
    {b W R C : ℝ} (hb : 0≤b) (hb1 : b≤1/4) (hW : ∑j,‖q j‖^2=W)
    (hR : ∑j,(q j).re=R) (hJ : (∑j,(q j).im^2)≤C*W) (hC : 2*C+2*b/3+1/8≤1) (hr : 0<R) :
    (∫u in (0:ℝ)..b,u*directMajorant q u 1) ≤ (4/3)*W/R^2 := by
  let c := (4/3)*W
  have hw : 0≤W := hW ▸ Finset.sum_nonneg (fun j _ => sq_nonneg ‖q j‖)
  have hc : 0≤c := by dsimp [c]; positivity
  have h := intervalIntegral.integral_mono_on (μ:=volume) hb
    ((by unfold directMajorant; fun_prop : Continuous (fun u : ℝ => u*directMajorant q u 1)).intervalIntegrable 0 b)
    ((by fun_prop : Continuous (fun u : ℝ => u*(c*Real.exp (-R*u)))).intervalIntegrable 0 b)
    (fun u hu => mul_le_mul_of_nonneg_left (compact_signed_short_majorant_general q hq hu.1 (hu.2.trans hb1) hW hR hJ (by linarith only [hC,hu.2])) hu.1)
  apply h.trans
  let F (t : ℝ) := -c*(R*t+1)*Real.exp (-R*t)/R^2
  have dF (t : ℝ) : HasDerivAt F (t*(c*Real.exp (-R*t))) t := by
    have hl := (((hasDerivAt_id t).const_mul R).add_const 1).const_mul (-c)
    have he := ((hasDerivAt_id t).const_mul (-R)).exp
    convert (hl.mul he).div_const (R^2) using 1 <;> first | rfl | (dsimp [F]; field_simp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dF t)
    ((by fun_prop : Continuous (fun t : ℝ => t*(c*Real.exp (-R*t)))).intervalIntegrable 0 b)]
  have hneg : F b≤0 := by
    dsimp only [F]; apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (by positivity)) (Real.exp_pos _).le
  have hzero : F 0= -c/R^2 := by simp [F]
  rw [hzero,neg_div,sub_neg_eq_add]; exact add_le_of_nonpos_left hneg

theorem compact_signed_short_integral {m : ℕ} (q : Fin m → ℂ) (hq : ∀j, ‖q j‖≤1)
    {b W R : ℝ} (hb : 0≤b) (hb1 : b≤1/4) (hW : ∑j,‖q j‖^2=W)
    (hR : ∑j,(q j).re=R) (hJ : (∑j,(q j).im^2)≤W/4) (hr : 0<R) :
    (∫u in (0:ℝ)..b,u*directMajorant q u 1) ≤ (4/3)*W/R^2 := by
  apply compact_signed_short_integral_general q hq hb hb1 hW hR (C:=1/4) (by linarith only [hJ]) (by linarith only [hb1]) hr

end Borcea
