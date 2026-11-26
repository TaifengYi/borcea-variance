import Borcea.FiniteLogRadius
import Borcea.TwoRay

namespace Borcea.FiniteExclusions
open BorceaVariance MomentCertificate

/-- Distance from the signed critical radius to a closed mark interval. -/
noncomputable def rayDistance (A B y : ℝ) := max 0 (max (A-y) (y-B))

private theorem rayDistance_le {A B a y : ℝ} (hA : A ≤ a) (hB : a ≤ B) :
    rayDistance A B y ≤ |y-a| := by
  exact max_le (abs_nonneg _) (max_le
    (by linarith [neg_abs_le (y-a)]) (by linarith [le_abs_self (y-a)]))

/-- The critical lower-support expression on a single real ray in the
five-thirds and seven-fourths degree certificates. -/
noncomputable def criticalRay (A B t c₁ c₂ L h sg x : ℝ) :=
  sg/x-c₁*sg*x-c₂/x^2+L*(rayDistance A B (sg*x))^t+h*Real.log x

private theorem critical_ray_point {a A B R t c₁ c₂ L h K : ℝ} (ζ : ℂ)
    (haA : A ≤ a) (haB : a ≤ B) (ht : 0≤t) (ht2 : t≤2) (hL : 0≤L)
    (hx : 1≤‖(a:ℂ)-ζ‖) (hR : ‖(a:ℂ)-ζ‖≤R)
    (hray : ∀ x ∈ Set.Icc 1 R, ∀ sg : ℝ, sg=1 ∨ sg= -1 →
      K ≤ criticalRay A B t c₁ c₂ L h sg x) :
    K ≤ ((a:ℂ)-ζ)⁻¹.re-c₁*(a-ζ.re)-c₂*‖((a:ℂ)-ζ)⁻¹‖^2+
      L*‖ζ‖^t+h*Real.log ‖(a:ℂ)-ζ‖ := by
  let v := (a:ℂ)-ζ
  let x := ‖v‖
  let w := positiveRay x v.re
  have hx0 : 0<x := zero_lt_one.trans_le hx
  obtain ⟨hw,hw1,hmix⟩ := positiveRay_props (Complex.abs_re_le_norm v)
  change 0 ≤ w at hw
  change w ≤ 1 at hw1
  change w*x-(1-w)*x=v.re at hmix
  have hv : v-(a:ℂ) = -ζ := by dsimp [v]; ring
  have hpow := twoRay_cost v a ht ht2
  rw [hv,norm_neg] at hpow
  change w*|x-a|^t+(1-w)*|-x-a|^t ≤ ‖ζ‖^t at hpow
  have hr (sg : ℝ) (hsg : sg=1 ∨ sg= -1) :
      K ≤ sg/x-c₁*sg*x-c₂/x^2+L*|sg*x-a|^t+h*Real.log x := by
    have hh := hray x ⟨hx,hR⟩ sg hsg
    have hd := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_max_left _ _)
      (rayDistance_le (y:=sg*x) haA haB) ht) hL
    dsimp only [criticalRay,rayDistance] at hh
    linarith
  have hplus := mul_le_mul_of_nonneg_left (hr 1 (Or.inl rfl)) hw
  have hminus := mul_le_mul_of_nonneg_left (hr (-1) (Or.inr rfl)) (sub_nonneg.mpr hw1)
  simp only [one_mul,mul_one,neg_one_mul,mul_neg,neg_div] at hplus hminus
  have hmix' : w*(1/x)-(1-w)*(1/x)=v.re/x^2 := by
    rw [← hmix]; field_simp
  have hre : v.re = a-ζ.re := by simp [v]
  change K ≤ v⁻¹.re-c₁*(a-ζ.re)-c₂*‖v⁻¹‖^2+L*‖ζ‖^t+h*Real.log x
  rw [Complex.inv_re,Complex.normSq_eq_norm_sq,norm_inv,inv_pow,← hre]
  change K ≤ v.re/x^2-c₁*v.re-c₂*(x^2)⁻¹+L*‖ζ‖^t+h*Real.log x
  simp only [div_eq_mul_inv] at hplus hminus hmix' ⊢
  nlinarith only [hplus,hminus,hmix',congrArg (c₁*·) hmix,mul_le_mul_of_nonneg_left hpow hL]

/-- Averaging simultaneous lower supports from the two real critical rays
gives the signed lower bound used in degree 7–10 and the finite register.
The moment and log caps can be supplied by any valid physical estimates. -/
theorem critical_fractional_dual {m : ℕ} (hm : 0<m) (a : ℝ) (ζ : Fin m → ℂ)
    (hc : ∑ j, ζ j=0) {A B R t c₁ c₂ L h K T J : ℝ} (haA : A≤a) (haB : a≤B)
    (ht : 0≤t) (ht2 : t≤2) (hL : 0≤L) (hh : 0≤h)
    (hfar : ∀ j, 1≤‖(a:ℂ)-ζ j‖) (hR : ∀ j, ‖(a:ℂ)-ζ j‖≤R)
    (hT : (∑ j, ‖ζ j‖^t)/(m:ℝ) ≤ T) (hJ : (∑ j,Real.log ‖(a:ℂ)-ζ j‖)/(m:ℝ) ≤ J)
    (hray : ∀ x ∈ Set.Icc 1 R, ∀ sg : ℝ, sg=1 ∨ sg= -1 →
      K ≤ criticalRay A B t c₁ c₂ L h sg x) :
    K+c₁*a+c₂*secondMoment (reciprocalFamily a ζ)-L*T-h*J ≤ (mean (reciprocalFamily a ζ)).re := by
  let q := reciprocalFamily a ζ
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun j _ =>
    critical_ray_point (ζ j) haA haB ht ht2 hL (hfar j) (hR j) hray)
  have hc' := congrArg Complex.re hc
  rw [Complex.re_sum,Complex.zero_re] at hc'
  have hμ := congrArg Complex.re (sum_eq_card_mul_mean hm q)
  simp only [Complex.re_sum,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] at hμ
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hc',sub_zero] at hs
  have hMoment := sum_sq_eq_card_mul_secondMoment hm q
  change K+c₁*a+c₂*secondMoment q-L*T-h*J ≤ (mean q).re
  apply (mul_le_mul_iff_right₀ hmR).mp
  dsimp only [q,reciprocalFamily] at hμ hMoment ⊢
  rw [hμ,hMoment] at hs
  nlinarith only [hs,mul_le_mul_of_nonneg_left ((div_le_iff₀ hmR).mp hT) hL,
    mul_le_mul_of_nonneg_left ((div_le_iff₀ hmR).mp hJ) hh]

end Borcea.FiniteExclusions
