import Borcea.EndpointInnerEliminatedMoments
import Borcea.EndpointInnerRatioPhysics

namespace Borcea.InnerSignedAnnulus
open BorceaVariance
noncomputable section

def phase (a s r t : ℝ) : ℝ :=
  max (r*t*(1-(2+a^2/4+a^3/2)*t)+(1/2-a*(1/s-1)/4)*t^2-
    a*t^2*|t/3-1/4|) (r*t-t^2/2-a*t^3/3) - a^2*t^4/(4*(1-a))

def coefficient (a s b t : ℝ) : ℝ :=
  (1+a*t*b)*((1+s)/(2*s))+(a*t)^2/2+(a*t)^2/(1-a*t)

theorem eliminated_product {m : ℕ} (q : Fin m→ℂ) (hq : ∀j,‖q j‖≤1)
    {a s W r : ℝ} (ha : 0<a) (ha1 : a<1) (hs : 0<s) (hw : 0<W)
    (hmw : (m:ℝ)*s=W) (hW : ∑j,‖q j‖^2=W) (hr : 0<r)
    (hR : ∑j,(q j).re=a*W*r)
    (hJ : a*(∑j,(q j).im^2)≤2*(1+a)*(∑j,(q j).re))
    (hEnd : ∑j,‖1-(a:ℂ)*q j‖≤(m:ℝ)) {t : ℝ} (ht : 0≤t) (ht1 : t≤1) :
    ‖originProduct q a t‖ ≤ Real.exp (-(a^2*W)*phase a s r t) := by
  let U := (∑j,(q j).im^2)/W
  let κ := (∑j,(q j^3).re)/W
  have hu : (∑j,(q j).im^2)=W*U := by dsimp only [U];field_simp
  have hk : (∑j,(q j^3).re)=W*κ := by dsimp only [κ];field_simp
  have hwk : |κ|≤1 := by
    have hnorm : ‖∑j,q j^3‖≤∑j,‖q j‖^2 := (norm_sum_le (s:=Finset.univ) (fun j=>q j^3)).trans
      (Finset.sum_le_sum (s:=Finset.univ) (fun j _=>by
        rw [norm_pow]
        exact pow_le_pow_of_le_one (norm_nonneg _) (hq j) (by decide : 2≤3)))
    rw [hW] at hnorm
    dsimp only [κ]
    rw [abs_div,abs_of_pos hw,div_le_one hw,←Complex.re_sum]
    exact (Complex.abs_re_le_norm _).trans hnorm
  have hu1 : U≤1 := by
    apply (div_le_one hw).mpr
    rw [←hW]
    apply Finset.sum_le_sum
    intro j _
    simpa using pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm (q j)) 2
  have H := inner_angular_cubic q hq ha ha1.le hw hW hu hR hk (d:=r) (Δ:=0)
      (by simpa using hEnd) hr.le (by simp)
  have hratio : (m:ℝ)/W=1/s := by field_simp;linarith only [hmw]
  rw [hratio] at H
  have hU : U≤2*(1+a)*r := by
    rw [hu,hR] at hJ
    apply (mul_le_mul_iff_right₀ (mul_pos ha hw)).mp
    linarith only [show a*W*U≤a*W*(2*(1+a)*r) by nlinarith only [hJ]]
  have hφ := inner_eliminated_cubic_phase (t:=t) ha.le hr hwk hU H
  have h₁ : phase a s r t≤r*t+(1/2-U)*t^2+(a/3)*κ*t^3-a^2*t^4/(4*(1-a)) := by
    unfold phase
    apply sub_le_sub_right
    refine max_le hφ ?_
    nlinarith only [mul_le_mul_of_nonneg_right hu1 (sq_nonneg t),
      mul_le_mul_of_nonneg_right (abs_le.mp hwk).1 (mul_nonneg ha.le (pow_nonneg ht 3))]
  have h₂ := endpoint_signed_cubic_scaled q hq ha.le ha1 ht ht1 hW hu hR hk.ge
  have he : Real.log ‖originProduct q a t‖≤-(a^2*W)*phase a s r t := by
    simp only [originProduct,QuadraticTangZhang.originProduct,Complex.ofReal_mul] at h₂ ⊢
    nlinarith only [h₂,mul_le_mul_of_nonneg_left h₁ (mul_nonneg (sq_nonneg a) hw.le)]
  by_cases hz : ‖originProduct q a t‖=0
  · rw [hz];positivity
  exact (Real.log_le_iff_le_exp (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))).mp he

theorem eliminated_coefficient {m : ℕ} (q : Fin m→ℂ) (hq : ∀j,‖q j‖≤1)
    {a s W : ℝ} (ha : 0<a) (ha1 : a<1) (hs : 0<s) (hs1 : s≤1) (hw : 0<W)
    (hmw : (m:ℝ)*s=W) (hW : ∑j,‖q j‖^2=W)
    (hμ : ∑j,q j=(m:ℂ)*mean q) {t : ℝ} (ht : 0≤t) (ht1 : t≤1) :
    ‖QuadraticTangZhang.originErrorSum q a t‖≤
      ‖originProduct q a t‖*(W*coefficient a s ‖mean q‖ t) := by
  let c := (∑j,q j^2)/(W:ℂ)
  have hC : ∑j,q j^2=(W:ℂ)*c := by dsimp only [c];field_simp [Complex.ofReal_ne_zero.mpr hw.ne']
  have hN : ‖∑j,q j^2‖=W*‖c‖ := by rw [hC,norm_mul,Complex.norm_of_nonneg hw.le]
  have hcn : ‖c‖≤1 := by
    apply (mul_le_mul_iff_right₀ hw).mp
    rw [mul_one,←hN,←hW]
    calc
      ‖∑ j,q j^2‖ ≤ ∑j,‖q j^2‖ := norm_sum_le _ _
      _ = _ := Finset.sum_congr rfl fun j _=>norm_pow _ _
  have hM := endpoint_signed_cubic_modulus q hq hs.le hs1 hcn hμ (by
    rw [hC,←hmw];push_cast;ring) (hW.trans hmw.symm)
  rw [hmw] at hM
  have hD := hM.trans (mul_le_mul_of_nonneg_left (min_le_right ..) hw.le)
  have he := inner_eliminated_modulus hs hs1 (norm_nonneg _) hcn (mul_nonneg ha.le ht)
    (norm_nonneg (mean q))
  apply (endpoint_signed_errorSum q hq ha.le ha1 ht ht1).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [hN,hW]
  unfold coefficient
  nlinarith only [mul_le_mul_of_nonneg_left hD (mul_nonneg ha.le ht),
    mul_le_mul_of_nonneg_left he hw.le]

end
end Borcea.InnerSignedAnnulus
