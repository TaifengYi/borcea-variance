import Borcea.EndpointCompactSignedSplit
import Borcea.EndpointCompactWideMoments

namespace Borcea
open BorceaVariance MeasureTheory Set

/-- Signed quadratic curvature on the initial quarter of the direct ray. -/
theorem middle_signed_product_curvature {m : ℕ} (q : Fin m → ℂ) (hq : ∀j, ‖q j‖≤1)
    {u W R C k : ℝ} (hu : 0≤u) (hu1 : u≤1/4) (hW : ∑j,‖q j‖^2=W)
    (hR : ∑j,(q j).re=R) (hJ : (∑j,(q j).im^2)≤C*W) (hC : 2*C+2*u/3+1/24+2*k≤1) :
    ‖∏j,(1-(u:ℂ)*q j)‖≤Real.exp (-R*u-k*W*u^2) := by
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
  have h4 : u^4/(4*(1-u)) ≤ u^2/48 := by
    rw [div_le_iff₀ (by positivity)]
    have h2 := pow_le_pow_left₀ hu hu1 2
    nlinarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg u),mul_le_mul_of_nonneg_left hu1 (sq_nonneg u)]
  have h3 := mul_le_mul_of_nonneg_right hu1 (sq_nonneg u)
  rw [hW,hR] at he
  have hl : Real.log ‖∏j,(1-(u:ℂ)*q j)‖≤-R*u-k*W*u^2 := by
    nlinarith only [he,mul_le_mul_of_nonneg_left hQ (sq_nonneg u),
      mul_le_mul_of_nonneg_left h₃ (pow_nonneg hu 3),mul_le_mul_of_nonneg_right h4 hw,
      mul_le_mul_of_nonneg_right hC (mul_nonneg (sq_nonneg u) hw),mul_nonneg (sq_nonneg u) hw]
  by_cases hz : ‖∏j,(1-(u:ℂ)*q j)‖=0
  · rw [hz]; positivity
  · exact (Real.log_le_iff_le_exp (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))).mp hl

/-- Retaining the missing factor's own linear cost subtracts at most two
from the total real drift in the short signed integral. -/
theorem middle_signed_curved_majorant {m : ℕ} (q : Fin m → ℂ) (hq : ∀j, ‖q j‖≤1)
    {u W R C k : ℝ} (hu : 0≤u) (hub : u≤1/4) (hW : ∑j,‖q j‖^2=W)
    (hR : ∑j,(q j).re=R) (hJ : (∑j,(q j).im^2)≤C*W)
    (hC : 2*C+2*u/3+1/24+2*k≤1) :
    directMajorant q u 1 ≤ W*Real.exp (-(R-2)*u-k*W*u^2) := by
  let F j := ‖1-(u:ℂ)*q j‖
  have hm j : 1-u≤F j := by
    have h := norm_sub_norm_le (1:ℂ) ((u:ℂ)*q j)
    rw [norm_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg hu] at h
    dsimp only [F]
    linarith only [h,mul_le_of_le_one_right hu (hq j)]
  have hpos : 0<1-u := by linarith only [hub]
  have hnum : 1 ≤ (1-u)*Real.exp (2*u) := by
    nlinarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*u)) hpos.le,
      mul_le_mul_of_nonneg_right hub hu]
  have hp := middle_signed_product_curvature q hq hu hub hW hR hJ hC
  rw [norm_prod] at hp
  have hd j : ∏ k ∈ Finset.univ.erase j, F k ≤ Real.exp (-(R-2)*u-k*W*u^2) := by
    let P := ∏ k ∈ Finset.univ.erase j, F k
    have hP : 0≤P := Finset.prod_nonneg fun _ _ => norm_nonneg _
    have he := Finset.prod_erase_mul Finset.univ F (Finset.mem_univ j)
    change (∏i,F i) ≤ _ at hp
    rw [←he] at hp
    have hprod : P * (1-u) ≤ Real.exp (-R*u-k*W*u^2) :=
      (mul_le_mul_of_nonneg_left (hm j) hP).trans hp
    have hh := mul_le_mul_of_nonneg_right hprod (Real.exp_nonneg (2*u))
    rw [←Real.exp_add] at hh
    change P ≤ _
    apply le_trans _ (hh.trans_eq (congrArg Real.exp (by ring : -R*u-k*W*u^2+2*u=-(R-2)*u-k*W*u^2)))
    nlinarith only [mul_le_mul_of_nonneg_left hnum hP]
  unfold directMajorant
  simp only [Complex.ofReal_one,mul_one]
  have h := Finset.sum_le_sum (s:=Finset.univ) fun j _ => mul_le_mul_of_nonneg_left (hd j) (sq_nonneg ‖q j‖)
  rw [←Finset.sum_mul,hW] at h
  exact h

theorem middle_signed_short_integral {m : ℕ} (q : Fin m → ℂ) (hq : ∀j, ‖q j‖≤1)
    {b W R C : ℝ} (hb : 0≤b) (hb1 : b≤1/4) (hW : ∑j,‖q j‖^2=W)
    (hR : ∑j,(q j).re=R) (hJ : (∑j,(q j).im^2)≤C*W) (hC : 2*C+2*b/3+1/24≤1)
    (hr : 2<R) : (∫u in (0:ℝ)..b,u*directMajorant q u 1) ≤ W/(R-2)^2 := by
  have hw : 0≤W := hW ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hh := intervalIntegral.integral_mono_on (μ:=volume) hb
    ((by unfold directMajorant; fun_prop : Continuous (fun u : ℝ => u*directMajorant q u 1)).intervalIntegrable 0 b)
    ((by fun_prop : Continuous (fun u : ℝ => W*(u*Real.exp (-(R-2)*u)))).intervalIntegrable 0 b)
    (by intro u hu
        have h := middle_signed_curved_majorant q hq hu.1 (hu.2.trans hb1) hW hR hJ (k:=0)
          (by linarith only [hu.2,hC])
        simp only [zero_mul,sub_zero] at h
        nlinarith only [mul_le_mul_of_nonneg_left h hu.1])
  rw [intervalIntegral.integral_const_mul] at hh
  have hi := integral_linear_exp (h:=0) (a:=b) hb (sub_pos.mpr hr)
  simp only [zero_div,zero_add,mul_zero,Real.exp_zero,mul_one] at hi
  exact hh.trans ((mul_le_mul_of_nonneg_left hi hw).trans_eq (by ring))

theorem middle_gaussian_tail_integral {W b a K : ℝ} (hk : 0<K) :
    (∫u in b..a,u*(W*3*Real.exp (-u^2*W/K))) ≤ 3*K/2*Real.exp (-b^2*W/K) := by
  let F (u : ℝ) := -(3*K/2)*Real.exp (-u^2*W/K)
  have hd u : HasDerivAt F (u*(W*3*Real.exp (-u^2*W/K))) u := by
    have d := (((((hasDerivAt_id u).pow 2).neg.mul_const W).div_const K).exp).const_mul (-(3*K/2))
    convert d using 1 <;> first | rfl | (dsimp [F]; field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    ((by fun_prop : Continuous (fun u : ℝ => u*(W*3*Real.exp (-u^2*W/K)))).intervalIntegrable _ _)]
  dsimp only [F]
  nlinarith only [mul_nonneg hk.le (Real.exp_nonneg (-a^2*W/K))]

end Borcea
