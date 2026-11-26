import Borcea.SupportRational
import Borcea.TwoRay
import Borcea.FiniteCells

namespace Borcea.FiniteExclusions.OrdinaryRays

open MomentCertificate FiniteCells Support

/-- Summing the two signs preserves the first ordinary inverse trace. -/
theorem support_of_rays {a k d L t C : ℝ} (ht : 0≤t) (ht2 : t≤2) (hL : 0≤L)
    (z : ℂ) (hne : (a:ℂ)-z≠0)
    (hray : ∀ sg : ℝ, sg=1 ∨ sg= -1 →
      let y := ‖(a:ℂ)-z‖
      Real.log y-k*(sg/y)+d*(a-sg*y)-L*|sg*y-a|^t ≤ C) :
    Real.log ‖(a:ℂ)-z‖-k*((a:ℂ)-z)⁻¹.re+d*z.re-L*‖z‖^t ≤ C := by
  let Y := (a:ℂ)-z
  let y := ‖Y‖
  let w := positiveRay y Y.re
  have hy : 0<y := norm_pos_iff.mpr hne
  obtain ⟨hw,hw',hmix⟩ := positiveRay_props (Complex.abs_re_le_norm Y)
  change 0≤w at hw
  change w≤1 at hw'
  change w*y-(1-w)*y=Y.re at hmix
  have hc := twoRay_cost Y a ht ht2
  rw [show Y-(a:ℂ)= -z by dsimp [Y]; ring,norm_neg] at hc
  change w*|y-a|^t+(1-w)*|-y-a|^t ≤ ‖z‖^t at hc
  have pos := mul_le_mul_of_nonneg_left (hray 1 (Or.inl rfl)) hw
  have neg := mul_le_mul_of_nonneg_left (hray (-1) (Or.inr rfl)) (sub_nonneg.mpr hw')
  change w*(Real.log y-k*(1/y)+d*(a-1*y)-L*|1*y-a|^t)≤_ at pos
  change (1-w)*(Real.log y-k*(-1/y)+d*(a- -1*y)-L*|-1*y-a|^t)≤_ at neg
  simp only [one_mul,neg_one_mul,neg_div] at pos neg
  have hr : Y.re=a-z.re := by simp [Y]
  have hm : w*(1/y)-(1-w)*(1/y)=Y.re/y^2 := by rw [← hmix]; field_simp
  change Real.log y-k*Y⁻¹.re+d*z.re-L*‖z‖^t ≤ C
  rw [Complex.inv_re,Complex.normSq_eq_norm_sq]
  change Real.log y-k*(Y.re/y^2)+d*z.re-L*‖z‖^t ≤ C
  nlinarith only [pos,neg,congrArg (k*·) hm,congrArg (d*·) (hmix.trans hr),
    mul_le_mul_of_nonneg_left hc hL]

/-- A rational supporting line to the signed power cost, parametrized
by the d-th root of its point of tangency. -/
theorem signed_tangent {p d : ℕ} (hd : 0<d) (hp : d≤p) {H : ℝ} (hH : 0<H)
    (x η : ℝ) (hη : |η|≤1) :
    ((p:ℝ)/(d:ℝ))*H^(p-d)*(η*x)-(((p:ℝ)/(d:ℝ))-1)*H^p ≤ |x|^((p:ℝ)/(d:ℝ)) := by
  have hdR : 0<(d:ℝ) := by exact_mod_cast hd
  have ht : 1≤(p:ℝ)/(d:ℝ) := (one_le_div hdR).mpr (by exact_mod_cast hp)
  have hpow := pow_pos hH d
  have g := one_add_mul_self_le_rpow_one_add (s:=|x|/H^d-1)
    (by linarith only [div_nonneg (abs_nonneg x) hpow.le]) ht
  rw [show 1+(|x|/H^d-1)=|x|/H^d by ring,Real.div_rpow (abs_nonneg x) hpow.le] at g
  have hed : (H^d)^((p:ℝ)/(d:ℝ))=H^p := by
    rw [← Real.rpow_natCast_mul hH.le,show (d:ℝ)*((p:ℝ)/(d:ℝ))=p by field_simp,
      Real.rpow_natCast]
  rw [hed,le_div_iff₀ (pow_pos hH p)] at g
  have mult : H^p=H^(p-d)*H^d := by rw [← pow_add,Nat.sub_add_cancel hp]
  have aux : η*x≤|x| := (le_abs_self _).trans ((abs_mul _ _).le.trans
    (mul_le_of_le_one_left (abs_nonneg x) hη))
  have lin := mul_le_mul_of_nonneg_left aux
    (mul_nonneg (zero_le_one.trans ht) (pow_nonneg hH.le (p-d)))
  apply le_trans _ g
  calc
    _ ≤ ((p:ℝ)/(d:ℝ))*H^(p-d)*|x|-(((p:ℝ)/(d:ℝ))-1)*H^p :=
      sub_le_sub_right lin _
    _ = _ := by rw [mult]; field_simp; ring

end Borcea.FiniteExclusions.OrdinaryRays
