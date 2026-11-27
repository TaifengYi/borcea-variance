import Borcea.MedianCoercivity
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Borcea

private theorem median_shift_factor {R S d x : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hd : 0 ≤ d) (hd1 : d ≤ 1/10) (hx : |x| ≤ 1)
    (hsq : S^2=R^2-2*d*R*x+d^2) (htri : S ≤ R+d) :
    S ≤ Real.exp (R-1-d*x+2*d^2-(Real.sqrt R-1)^2/2) := by
  let t := Real.sqrt R
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t^2=R := Real.sq_sqrt hR
  have hdx : d*x ≤ d := mul_le_of_le_one_right hd (abs_le.mp hx).2
  by_cases hsmall : R ≤ 1/4
  · have ht1 : t≤1/2 := by nlinarith only [ht2,hsmall,sq_nonneg (t-1/2),ht]
    have hRt : 2*R≤t := by nlinarith only [ht2,mul_nonneg ht (sub_nonneg.mpr ht1)]
    have he : 5/2*R-8/5≤R-1-d*x+2*d^2-(t-1)^2/2 := by
      nlinarith only [ht2,hRt,hd1,hdx,sq_nonneg d]
    apply htri.trans ((le_trans _ (Real.exp_le_exp.mpr he)))
    have h1 := Real.add_one_le_exp (5/2*R-3/5)
    have h275 : Real.exp 1≤11/4 := by linarith [Real.exp_one_lt_d9]
    have hlow : (R+d)*Real.exp 1≤Real.exp (5/2*R-3/5) := by
      nlinarith only [h1,mul_le_mul_of_nonneg_left h275 (add_nonneg hR hd),hsmall,hd1]
    rw [show 5/2*R-8/5=(5/2*R-3/5)-1 by ring,Real.exp_sub,le_div_iff₀ (Real.exp_pos _)]
    exact hlow
  · have hRp : 0<R := by linarith
    have htp : 0<t := Real.sqrt_pos.mpr hRp
    by_cases hz : S=0
    · rw [hz]; exact (Real.exp_pos _).le
    have hSp : 0<S := lt_of_le_of_ne hS (Ne.symm hz)
    have hlog := Real.log_le_sub_one_of_pos (div_pos (sq_pos_of_pos hSp) hRp)
    rw [Real.log_div (pow_ne_zero 2 hz) hRp.ne',Real.log_pow] at hlog
    have harg : R^2-2*d*R*x+d^2 ≤ R*(R-2*d*x+4*d^2) := by
      nlinarith only [mul_nonneg (sq_nonneg d) (show 0 ≤ 4*R-1 by linarith)]
    have hfrac : S^2/R ≤ R-2*d*x+4*d^2 := by rw [div_le_iff₀ hRp,hsq]; linarith only [harg]
    have hrlog := Real.log_le_sub_one_of_pos htp
    have heq : Real.log R = 2*Real.log t := by rw [←ht2,Real.log_pow]; norm_num
    apply (Real.log_le_iff_le_exp hSp).mp
    change Real.log S ≤ R-1-d*x+2*d^2-(t-1)^2/2
    nlinarith only [hlog,hfrac,heq,hrlog,ht2,sq_nonneg (t-1)]

theorem radial_sqrt_deficit {n : ℕ} (hn : 0<n) (r : Fin n → ℝ)
    (hr : ∀j, 0 ≤ r j) (hs : ∑ j, r j=n) :
    (n:ℝ)*((∑j, |r j-1|)/(n:ℝ))^2 ≤ 4*∑ j,(Real.sqrt (r j)-1)^2 := by
  let t (j) := Real.sqrt (r j)
  have ht j : 0 ≤ t j := Real.sqrt_nonneg _
  have h2 j : (t j)^2 = r j := Real.sq_sqrt (hr j)
  have fac j : |t j-1| *(t j+1) = |r j-1| := by
    rw [← abs_of_nonneg (show 0 ≤ t j+1 by linarith only [ht j]),←abs_mul,←h2 j]
    congr 1; ring
  have hs : ∑ j,(t j+1)^2 ≤ 4*(n:ℝ) := by
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ =>
      (show (t j+1)^2 ≤ 2*r j+2 by nlinarith only [h2 j,sq_nonneg (t j-1)]))
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,hs,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    linarith only [h]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => |t j-1|) (fun j => t j+1)
  simp only [fac,sq_abs] at hcs
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have h := hcs.trans (mul_le_mul_of_nonneg_left hs (Finset.sum_nonneg fun j _ => sq_nonneg (t j-1)))
  change (n:ℝ)*((∑ j, |r j-1|)/(n:ℝ))^2 ≤ 4*∑ j,(t j-1)^2
  rw [div_pow,mul_div_assoc',div_le_iff₀ (sq_pos_of_pos hp)]
  nlinarith only [mul_le_mul_of_nonneg_left h hp.le]

/-- Signed median directions and the factor estimate before taking a product. -/
theorem endpoint_median_shift_factors_strong {n : ℕ} (z : Fin n → ℂ)
    (hmed : ∀ c : ℂ, (∑ j,‖z j‖) ≤ ∑ j,dist (z j) c)
    {ε : ℝ} (he : 0≤ε) (he1 : ε≤1/10) :
    ∃ x : Fin n → ℝ, (∀ j, |x j|≤1) ∧ (∑ j,x j)=0 ∧
      ∀ j, ‖(ε:ℂ)-z j‖ ≤ Real.exp
        (‖z j‖-1-ε*x j+2*ε^2-(Real.sqrt ‖z j‖-1)^2/2) := by
  obtain ⟨x,hx,hproj,hxs⟩ := median_directions z (fun c => by simpa only [dist_eq_norm] using hmed c)
  have hpt j : ‖(ε:ℂ)-z j‖ ≤ Real.exp (‖z j‖-1-ε*x j+2*ε^2-(Real.sqrt ‖z j‖-1)^2/2) := by
    apply median_shift_factor (norm_nonneg _) (norm_nonneg _) he he1 (hx j) _ _
    · have hrex : (z j).re=‖z j‖*x j := by
        by_cases hz : z j=0
        · simp [hz]
        · rw [hproj j hz]; field_simp
      rw [Complex.sq_norm,Complex.normSq_apply]
      simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,zero_sub]
      have hid : ‖z j‖^2=(z j).re^2+(z j).im^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; ring
      nlinarith only [hid,congrArg (fun y : ℝ => ε*y) hrex]
    · simpa only [Complex.norm_real,Real.norm_of_nonneg he,add_comm] using norm_sub_le (ε:ℂ) (z j)
  exact ⟨x,hx,hxs,hpt⟩

theorem endpoint_median_shift_factors {n : ℕ} (z : Fin n → ℂ)
    (hmed : ∀ c : ℂ, (∑ j,‖z j‖) ≤ ∑ j,dist (z j) c)
    {ε : ℝ} (he : 0≤ε) (he1 : ε≤1/10) :
    ∃ x : Fin n → ℝ, (∀ j, |x j|≤1) ∧ (∑ j,x j)=0 ∧
      ∀ j, ‖(ε:ℂ)-z j‖ ≤ Real.exp
        (‖z j‖-1-ε*x j+2*ε^2-(Real.sqrt ‖z j‖-1)^2/4) := by
  obtain ⟨x,hx,hxs,h⟩ := endpoint_median_shift_factors_strong z hmed he he1
  exact ⟨x,hx,hxs,fun j => (h j).trans (Real.exp_le_exp.mpr (by linarith only [sq_nonneg (Real.sqrt ‖z j‖-1)]))⟩

/-- The median cancels the linear term of the translated product; the mean
absolute radial deviation leaves a quadratic penalty in its exponent. -/
theorem endpoint_median_shift_exp_strong {n : ℕ} (hn : 0<n) (z : Fin n → ℂ)
    (ht : ∑ j, ‖z j‖ = n) (hmed : ∀ c : ℂ, (∑ j, ‖z j‖) ≤ ∑ j, dist (z j) c)
    {ε ω : ℝ} (he : 0 ≤ ε) (he1 : ε ≤ 1/10) (hω : 0 ≤ ω)
    (hdev : ω ≤ (∑ j, |‖z j‖-1|)/(n:ℝ)) :
    ∏ j, ‖(ε:ℂ)-z j‖ ≤ Real.exp ((n:ℝ)*(2*ε^2-ω^2/8)) := by
  obtain ⟨x,_,hxs,hpt⟩ := endpoint_median_shift_factors_strong z hmed he he1
  have h := Finset.prod_le_prod (s:=Finset.univ) (fun j _ => norm_nonneg ((ε:ℂ)-z j)) (fun j _ => hpt j)
  rw [←Real.exp_sum] at h
  apply h.trans (Real.exp_le_exp.mpr _)
  have hr := radial_sqrt_deficit hn (fun j => ‖z j‖) (fun j => norm_nonneg _) ht
  have hω' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hω hdev 2) (Nat.cast_nonneg n)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_div,ht,hxs,mul_zero,sub_zero,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] 
  linarith only [hr,hω']

theorem endpoint_median_shift_exp {n : ℕ} (hn : 0<n) (z : Fin n → ℂ)
    (ht : ∑ j, ‖z j‖ = n) (hmed : ∀ c : ℂ, (∑ j, ‖z j‖) ≤ ∑ j, dist (z j) c)
    {ε ω : ℝ} (he : 0 ≤ ε) (he1 : ε ≤ 1/10) (hω : 0 ≤ ω)
    (hdev : ω ≤ (∑ j, |‖z j‖-1|)/(n:ℝ)) :
    ∏ j, ‖(ε:ℂ)-z j‖ ≤ Real.exp ((n:ℝ)*(2*ε^2-ω^2/16)) := by
  apply (endpoint_median_shift_exp_strong hn z ht hmed he he1 hω hdev).trans
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg ω]) (Nat.cast_nonneg n))

theorem endpoint_median_shift_half {n : ℕ} (hn : 0<n) (z : Fin n → ℂ)
    (ht : ∑ j, ‖z j‖ = n) (hmed : ∀ c : ℂ, (∑ j, ‖z j‖) ≤ ∑ j, dist (z j) c)
    {ε ω : ℝ} (he : 0 ≤ ε) (he1 : ε ≤ 1/10) (hω : 0 ≤ ω)
    (hdev : ω ≤ (∑ j, |‖z j‖-1|)/(n:ℝ)) (hshift : 8*ε ≤ ω)
    (hsize : 32 ≤ (n:ℝ)*ω^2) :
    ∏ j, ‖(ε:ℂ)-z j‖ ≤ 1/2 := by
  have h := endpoint_median_shift_exp hn z ht hmed he he1 hω hdev
  have harg : (n:ℝ)*(2*ε^2-ω^2/16) ≤ -1 := by
    nlinarith only [hsize,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0≤8*ε) hshift 2) (Nat.cast_nonneg n)]
  apply h.trans ((Real.exp_le_exp.mpr harg).trans _)
  rw [Real.exp_neg,←inv_eq_one_div]
  exact inv_anti₀ (by norm_num : 0<(2:ℝ)) Real.exp_one_gt_two.le

end Borcea
