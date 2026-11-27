import Borcea.EndpointInnerSignedHighCell

namespace Borcea.InnerRadial
open BorceaVariance

/-- Retaining the signed real first moment inside the deleted-factor average. -/
theorem weighted_resolvent {m : ℕ} (hm : 0<m) (q : Fin m→ℂ) (hq : ∀j,‖q j‖≤1)
    {a u r : ℝ} (ha : 0≤a) (hu : 0≤u) (hu1 : u<1)
    (hs : 0<secondMoment q) (hR : (mean q).re = r*a*secondMoment q) :
    directMajorant q u 1 ≤ ((m:ℝ)*secondMoment q)*
      (1+u*(r*a+1/secondMoment q-1)+u^2/(1-u))*‖originProduct q u 1‖ := by
  let F (j : Fin m) := ‖(1:ℂ)-(u:ℂ)*q j‖
  let W := (m:ℝ)*secondMoment q
  let P := ‖originProduct q u 1‖
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hW : (∑j,‖q j‖^2)=W := sum_sq_eq_card_mul_secondMoment hm q
  have hR' : (∑j,(q j).re)=W*(r*a) := by
    change (∑j,(q j).re)/(m:ℝ)=r*a*secondMoment q at hR
    dsimp only [W]
    nlinarith only [(div_eq_iff hmR.ne').mp hR]
  have hr (j) : |(q j).re|≤1 := (Complex.abs_re_le_norm _).trans (hq j)
  have fd (j) : 1-u*(q j).re ≤ F j := by
    have H := Complex.re_le_norm ((1:ℂ)-(u:ℂ)*q j)
    simpa [F,Complex.mul_re] using H
  have wr (j) : 0<1-u*(q j).re := by
    linarith only [mul_le_of_le_one_right hu (abs_le.mp (hr j)).2,hu1]
  have pos (j) : 0<F j := (wr j).trans_le (fd j)
  have atom (j) : 1/F j ≤ 1+u*(q j).re+u^2/(1-u) := by
    let x := u*(q j).re
    have hx : |x|≤u := by dsimp only [x];rw [abs_mul,abs_of_nonneg hu];exact mul_le_of_le_one_right hu (hr j)
    have small : x^2≤u^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx 2
    have hxn : 0<1-x := wr j
    have id : 1/(1-x) = 1+x+x^2/(1-x) := by field_simp;ring
    apply (one_div_le_one_div_of_le hxn (fd j)).trans
    rw [id]
    exact add_le_add (le_refl (1+x)) (div_le_div₀ (sq_nonneg u) small (sub_pos.mpr hu1)
      (sub_le_sub_left (le_trans (le_abs_self x) hx) 1))
  have prodj (j) : (∏k∈Finset.univ.erase j,F k) = (1/F j)*P := by
    rw [one_div,←div_eq_inv_mul,eq_div_iff (pos j).ne']
    dsimp only [P,originProduct,QuadraticTangZhang.originProduct]
    rw [norm_prod];simp only [Complex.ofReal_one,mul_one]
    exact (Finset.prod_erase_mul _ _ (Finset.mem_univ j))
  have boundRe : (∑j,‖q j‖^2*(q j).re) ≤ W*(r*a)+((m:ℝ)-W) := by
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _=>
      show ‖q j‖^2*(q j).re ≤ (q j).re+(1-‖q j‖^2) from by
        have h2 := pow_le_one₀ (norm_nonneg _) (hq j) (n:=2)
        nlinarith only [mul_nonneg (sub_nonneg.mpr h2) (show 0≤1+(q j).re by linarith only [(abs_le.mp (hr j)).1])])
    simpa only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,hW,hR'] using h
  have hsum : (∑j,‖q j‖^2*(1/F j)) ≤ W*(1+u*(r*a+1/secondMoment q-1)+u^2/(1-u)) := by
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _=>mul_le_mul_of_nonneg_left (atom j) (sq_nonneg ‖q j‖))
    apply h.trans
    simp_rw [mul_add,mul_one,show ∀j, ‖q j‖^2*(u*(q j).re)=u*(‖q j‖^2*(q j).re) by intro j;ring]
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul,hW]
    have eq : W*(1/secondMoment q)=(m:ℝ) := by dsimp only [W];field_simp
    nlinarith only [mul_le_mul_of_nonneg_left boundRe hu,congrArg (fun x=>u*x) eq]
  have hd : directMajorant q u 1=(∑j,‖q j‖^2*(1/F j))*P := by
    rw [Finset.sum_mul]
    unfold directMajorant
    simp only [Complex.ofReal_one,mul_one]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_assoc]
    exact congrArg (fun v=>‖q j‖^2*v) (prodj j)
  rw [hd]; exact mul_le_mul_of_nonneg_right hsum (norm_nonneg _)

end Borcea.InnerRadial
