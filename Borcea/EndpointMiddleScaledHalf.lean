import Borcea.EndpointMiddlePositiveShort10
import Borcea.EndpointMiddlePositiveTail15
import Borcea.EndpointSmallMassSound

namespace Borcea.ScaledDrift
open BorceaVariance MeasureTheory Set

/-- The one-factor loss in an exponential estimate for a product of
nonnegative moduli is at most e, uniformly in the omitted index. -/
theorem deleted_mean_exp {m : ℕ} (hm : 0<m) (q : Fin m → ℂ) (a t : ℝ) :
    directMajorant q a t ≤ (m:ℝ)*secondMoment q*
      (3*Real.exp ((m:ℝ)*(factorMean q a t-1))) := by
  let F j := ‖(1:ℂ)-(a:ℂ)*(t:ℂ)*q j‖
  apply weighted_deleted_product_bound hm q (fun j => (1:ℂ)-(a:ℂ)*(t:ℂ)*q j)
  intro j
  rw [norm_prod]
  have he := Finset.prod_le_prod (s:=Finset.univ.erase j) (fun k _ => (norm_nonneg _ : 0≤F k))
    (fun k _ => (by linarith only [Real.add_one_le_exp (F k-1)] : F k ≤ Real.exp (F k-1)))
  rw [←Real.exp_sum] at he
  apply he.trans
  have herr := Finset.sum_erase_add Finset.univ (fun k => F k-1) (Finset.mem_univ j)
  have hs : (∑k,F k)=(m:ℝ)*factorMean q a t := by
    dsimp only [F,factorMean]; rw [mul_div_cancel₀ _ (by exact_mod_cast hm.ne')]
  have hsum : (∑ k, (F k-1))=(m:ℝ)*factorMean q a t-m := by
    rw [Finset.sum_sub_distrib,hs]; simp
  rw [hsum] at herr
  calc
    _ ≤ Real.exp (1+(m:ℝ)*(factorMean q a t-1)) := Real.exp_le_exp.mpr
      (by nlinarith only [herr,(norm_nonneg _ : 0≤F j)])
    _ ≤ _ := by rw [Real.exp_add]; exact mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (Real.exp_nonneg _)

private theorem half_product {m : ℕ} (q : Fin m → ℂ) (hq : ∀j, ‖q j‖≤1)
    {u W R C : ℝ} (hu : 0≤u) (hu1 : u≤3/5) (hW : ∑j,‖q j‖^2=W)
    (hR : ∑j,(q j).re=R) (hJ : (∑j,(q j).im^2)≤C*W)
    : ‖∏j,(1-(u:ℂ)*q j)‖ ≤ Real.exp (-R*u+(17/24*u+C-1/2)*W*u^2) := by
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
  have h4 : u^4/(4*(1-u))≤3/8*u^3 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hu1 (pow_nonneg hu 3),pow_nonneg hu 3]
  rw [hW,hR] at he
  let B := 17/24*u+C-1/2
  have hl : Real.log ‖∏j,(1-(u:ℂ)*q j)‖ ≤ -R*u+B*W*u^2 := by
    dsimp only [B]
    nlinarith only [he,mul_le_mul_of_nonneg_left hQ (sq_nonneg u),
      mul_le_mul_of_nonneg_left h₃ (pow_nonneg hu 3),mul_le_mul_of_nonneg_right h4 hw,
      mul_nonneg (pow_nonneg hu 3) hw]
  by_cases hz : ‖∏j,(1-(u:ℂ)*q j)‖=0
  · rw [hz]; positivity
  exact (Real.log_le_iff_le_exp (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))).mp hl

theorem half_signed {m : ℕ} (q : Fin m → ℂ) (hq : ∀j, ‖q j‖≤1)
    {u W R C : ℝ} (hu : 0≤u) (hub : u≤3/5) (hW : ∑j,‖q j‖^2=W)
    (hR : ∑j,(q j).re=R) (hJ : (∑j,(q j).im^2)≤C*W)
    : directMajorant q u 1 ≤ W*Real.exp (-(R-5/2)*u+(17/24*u+C-1/2)*W*u^2) := by
  let F j := ‖1-(u:ℂ)*q j‖
  have hm j : 1-u≤F j := by
    have h := norm_sub_norm_le (1:ℂ) ((u:ℂ)*q j)
    rw [norm_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg hu] at h
    dsimp only [F]
    linarith only [h,mul_le_of_le_one_right hu (hq j)]
  have hpos : 0<1-u := by linarith only [hub]
  have hnum : 1 ≤ (1-u)*Real.exp (5/2*u) := by
    nlinarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (5/2*u)) hpos.le,
      mul_le_mul_of_nonneg_right hub hu]
  have hp := half_product q hq hu hub hW hR hJ
  rw [norm_prod] at hp
  have hd j : ∏ k ∈ Finset.univ.erase j, F k ≤ Real.exp ((-(R-5/2)*u+(17/24*u+C-1/2)*W*u^2)) := by
    let P := ∏ k ∈ Finset.univ.erase j, F k
    have hP : 0≤P := Finset.prod_nonneg fun _ _ => norm_nonneg _
    have he := Finset.prod_erase_mul Finset.univ F (Finset.mem_univ j)
    change (∏i,F i) ≤ _ at hp
    rw [←he] at hp
    have hprod : P * (1-u) ≤ Real.exp ((-R*u+(17/24*u+C-1/2)*W*u^2)) :=
      (mul_le_mul_of_nonneg_left (hm j) hP).trans hp
    have hh := mul_le_mul_of_nonneg_right hprod (Real.exp_nonneg (5/2*u))
    rw [←Real.exp_add] at hh
    change P ≤ _
    apply le_trans _ (hh.trans_eq (congrArg Real.exp (by ring : (-R*u+(17/24*u+C-1/2)*W*u^2)+5/2*u=(-(R-5/2)*u+(17/24*u+C-1/2)*W*u^2))))
    nlinarith only [mul_le_mul_of_nonneg_left hnum hP]
  unfold directMajorant
  simp only [Complex.ofReal_one,mul_one]
  have h := Finset.sum_le_sum (s:=Finset.univ) fun j _ => mul_le_mul_of_nonneg_left (hd j) (sq_nonneg ‖q j‖)
  rw [←Finset.sum_mul,hW] at h
  exact h

end Borcea.ScaledDrift
