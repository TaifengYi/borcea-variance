import Borcea.CriticalLogCell

namespace Borcea.FiniteExclusions
open BorceaVariance

noncomputable def jensenRadiusCoeff (R : ℝ) := 2*(R+1)^2/(3*R+1)

private theorem radial_log_slack {x : ℝ} (hx : 1 ≤ x) :
    (x-1)^2*(3*x+1)/(2*x^2*(x+1)) ≤ Real.log x-(1-x⁻¹^2)/2 := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have he := Real.le_log_one_add_of_nonneg (sub_nonneg.mpr hx)
  rw [add_sub_cancel, show x-1+2=x+1 by ring] at he
  calc
    _ = 2*(x-1)/(x+1)-(1-x⁻¹^2)/2 := by field_simp; ring
    _ ≤ _ := by linarith only [he]

theorem radial_log_slack_nonneg {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ Real.log x-(1-x⁻¹^2)/2 := by
  have hx0 := zero_lt_one.trans_le hx
  exact le_trans (by positivity) (radial_log_slack hx)

theorem radial_jensen_radius {x R : ℝ} (hx : 1 ≤ x) (hR : x ≤ R) :
    (x-1)*(1-x⁻¹^2) ≤ jensenRadiusCoeff R * (Real.log x-(1-x⁻¹^2)/2) := by
  have hx0 := zero_lt_one.trans_le hx
  have hR0 := hx0.trans_le hR
  have hcmp : jensenRadiusCoeff x ≤ jensenRadiusCoeff R := by
    unfold jensenRadiusCoeff
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hR)
      (show 0 ≤ 3*R*x+R+x-1 by nlinarith only [hx,hR,mul_nonneg hR0.le hx0.le])]
  calc
    _ = jensenRadiusCoeff x*((x-1)^2*(3*x+1)/(2*x^2*(x+1))) := by
      unfold jensenRadiusCoeff
      field_simp
      ring
    _ ≤ jensenRadiusCoeff x * _ := mul_le_mul_of_nonneg_left (radial_log_slack hx)
      (by unfold jensenRadiusCoeff; positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right hcmp (radial_log_slack_nonneg hx)

/-- The sum of the nonnegative Jensen gaps bounds every critical distance. -/
theorem critical_jensen_log_radius {m : ℕ} (hm : 0<m) (a : ℝ) (ζ : Fin m → ℂ)
    (hf : ∀ j, 1≤‖(a:ℂ)-ζ j‖) {J : ℝ}
    (hJ : (∑ j, Real.log ‖(a:ℂ)-ζ j‖)/(m:ℝ) ≤ J) (j : Fin m) :
    Real.log ‖(a:ℂ)-ζ j‖ ≤ (m:ℝ)*(J-(1-secondMoment (reciprocalFamily a ζ))/2)+1/2 := by
  let q := reciprocalFamily a ζ
  let d (k : Fin m) := ‖(a:ℂ)-ζ k‖
  let g (k : Fin m) := Real.log (d k)-(1-‖q k‖^2)/2
  have hg (k : Fin m) : 0 ≤ g k := by
    simpa only [g,q,d,reciprocalFamily,norm_inv] using radial_log_slack_nonneg (hf k)
  have h := Finset.single_le_sum (f:=g) (fun k _ => hg k) (Finset.mem_univ j)
  simp only [g,Finset.sum_sub_distrib,← Finset.sum_div,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one,sum_sq_eq_card_mul_secondMoment hm] at h
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have htot : (∑ k,Real.log (d k)) ≤ J*m := (div_le_iff₀ hmR).mp hJ
  change Real.log (d j) ≤ (m:ℝ)*(J-(1-secondMoment q)/2)+1/2
  linarith only [h,htot,sq_nonneg ‖q j‖]

/-- The signed reciprocal mean lies above a radius-dependent affine function of the
mean logarithm and reciprocal second moment. -/
theorem critical_jensen_real {m : ℕ} (hm : 0<m) (a : ℝ) (ζ : Fin m → ℂ)
    (hc : ∑ j,ζ j=0) (hf : ∀ j, 1≤‖(a:ℂ)-ζ j‖) {J R : ℝ}
    (hR : ∀ j, ‖(a:ℂ)-ζ j‖≤R) (hJ : (∑ j,Real.log ‖(a:ℂ)-ζ j‖)/(m:ℝ)≤J) :
    let s := secondMoment (reciprocalFamily a ζ)
    a-(1-s)-jensenRadiusCoeff R*(J-(1-s)/2) ≤ (mean (reciprocalFamily a ζ)).re := by
  let q := reciprocalFamily a ζ
  let d (j : Fin m) := ‖(a:ℂ)-ζ j‖
  let C := jensenRadiusCoeff R
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hR0 := (zero_lt_one.trans_le (hf ⟨0,hm⟩)).trans_le (hR _)
  have hC : 0≤C := by dsimp [C,jensenRadiusCoeff]; positivity
  have hne (j : Fin m) : (a:ℂ)-ζ j ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (hf j))
  have hi (j : Fin m) : a-(ζ j).re-(q j).re ≤
      (1-‖q j‖^2)+C*(Real.log (d j)-(1-‖q j‖^2)/2) := by
    have hrec := congrArg Complex.re (reciprocal_conjugate_formula a ζ hne j)
    simp only [Complex.mul_re,Complex.sub_re,Complex.ofReal_re,Complex.conj_re,
      Complex.ofReal_im,mul_zero,sub_zero] at hrec
    change (q j).re = (a-(ζ j).re)*‖q j‖^2 at hrec
    have hb : a-(ζ j).re ≤ d j := by simpa [d] using Complex.re_le_norm ((a:ℂ)-ζ j)
    have hq : ‖q j‖ = (d j)⁻¹ := norm_inv _
    have hqu := hq.trans_le (inv_le_one_of_one_le₀ (hf j))
    have hgap := sub_nonneg.mpr (show ‖q j‖^2 ≤ 1 by
      simpa using pow_le_pow_left₀ (norm_nonneg _) hqu 2)
    have hp := radial_jensen_radius (hf j) (hR j)
    change (d j-1)*(1-(d j)⁻¹^2) ≤ C*(Real.log (d j)-(1-(d j)⁻¹^2)/2) at hp
    rw [← hq] at hp
    nlinarith only [mul_le_mul_of_nonneg_right hb hgap,hrec,hp]
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hi j)
  have hcenter := congrArg Complex.re hc
  rw [Complex.re_sum] at hcenter
  have hmean := congrArg Complex.re (sum_eq_card_mul_mean hm q)
  simp only [Complex.re_sum,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    zero_mul,sub_zero] at hmean
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.sum_div,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,hcenter,
    Complex.zero_re,sub_zero,hmean,sum_sq_eq_card_mul_secondMoment hm] at hsum
  have htot : (∑ k,Real.log (d k)) ≤ J*m := (div_le_iff₀ hmR).mp hJ
  change a-(1-secondMoment q)-C*(J-(1-secondMoment q)/2) ≤ (mean q).re
  apply (mul_le_mul_iff_right₀ hmR).mp
  linarith only [hsum,mul_le_mul_of_nonneg_left htot hC]

/-- Rational cell version, with a 64th-power certificate for the radius. -/
theorem critical_jensen_radius_cell {m L : ℕ} (hL : 0<L) (hLm : L≤m) (a : ℝ) (ζ : Fin m → ℂ)
    (hc : ∑ j,ζ j=0) (hf : ∀ j,1≤‖(a:ℂ)-ζ j‖) {al sl sh diff R : ℝ}
    (hal : al≤a) (hsl : sl≤secondMoment (reciprocalFamily a ζ))
    (hsh : secondMoment (reciprocalFamily a ζ)≤sh) (hdiff : (∑ j,Real.log ‖(a:ℂ)-ζ j‖)≤diff)
    (hbase : 0≤1-(max 0 (diff-(L:ℝ)*(1-sh)/2)+1/2)/64)
    (hR : 1≤R*(1-(max 0 (diff-(L:ℝ)*(1-sh)/2)+1/2)/64)^64) :
    al-(1-sl)-jensenRadiusCoeff R*max 0 (diff/(L:ℝ)-(1-sh)/2) ≤
      (mean (reciprocalFamily a ζ)).re := by
  let s := secondMoment (reciprocalFamily a ζ)
  let t := max 0 (diff-(L:ℝ)*(1-sh)/2)+1/2
  have hm := hL.trans_le hLm
  have hLp : 0<(L:ℝ) := by exact_mod_cast hL
  have hmR : (L:ℝ)≤m := by exact_mod_cast hLm
  have hm0 := hLp.trans_le hmR
  have hdiff0 := (Finset.sum_nonneg (s:=Finset.univ) (fun j _ => Real.log_nonneg (hf j))).trans hdiff
  have hJ : (∑ j,Real.log ‖(a:ℂ)-ζ j‖)/(m:ℝ) ≤ diff/m :=
    div_le_div_of_nonneg_right hdiff hm0.le
  have hsu : s ≤ 1 := by
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun (j:Fin m) _ =>
      pow_le_pow_left₀ (norm_nonneg (reciprocalFamily a ζ j))
        ((norm_inv _).trans_le (inv_le_one_of_one_le₀ (hf j))) 2)
    simp only [sum_sq_eq_card_mul_secondMoment hm,one_pow,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one] at h
    apply (mul_le_mul_iff_right₀ hm0).mp
    simpa only [mul_one] using h
  have hR0 : 0<R := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h (pow_nonneg hbase 64)
    linarith only [this,hR]
  have hlog (j : Fin m) : Real.log ‖(a:ℂ)-ζ j‖ ≤ t := by
    have h := critical_jensen_log_radius hm a ζ hf hJ j
    change _ ≤ (m:ℝ)*(diff/m-(1-s)/2)+1/2 at h
    have hmdiv : (m:ℝ)*(diff/m)=diff := by field_simp
    have hsum := (mul_le_mul_of_nonneg_left (sub_le_sub_left hsh 1) hLp.le).trans
      (mul_le_mul_of_nonneg_right hmR (sub_nonneg.mpr hsu))
    dsimp only [t]
    change (L:ℝ)*(1-sh) ≤ (m:ℝ)*(1-s) at hsum
    linarith only [h,hmdiv,hsum,le_max_right 0 (diff-(L:ℝ)*(1-sh)/2)]
  have he : 1-t/64 ≤ Real.exp (-t/64) := by linarith only [Real.add_one_le_exp (-t/64)]
  have hepow := pow_le_pow_left₀ hbase he 64
  rw [← Real.exp_nat_mul] at hepow
  norm_num only [Nat.cast_ofNat] at hepow
  rw [show (64:ℝ)*(-t/64)= -t by ring,Real.exp_neg] at hepow
  have hexp : Real.exp t ≤ R := by
    have hx := hR.trans (mul_le_mul_of_nonneg_left hepow hR0.le)
    rwa [← div_eq_mul_inv,one_le_div (Real.exp_pos t)] at hx
  have hRad j : ‖(a:ℂ)-ζ j‖ ≤ R := (Real.log_le_iff_le_exp (zero_lt_one.trans_le (hf j))).mp (hlog j) |>.trans hexp
  have h := critical_jensen_real hm a ζ hc hf hRad hJ
  change a-(1-s)-jensenRadiusCoeff R*(diff/m-(1-s)/2) ≤ _ at h
  have hgap : diff/m-(1-s)/2 ≤ max 0 (diff/(L:ℝ)-(1-sh)/2) := by
    apply le_trans _ (le_max_right _ _)
    linarith only [div_le_div_of_nonneg_left hdiff0 hLp hmR,show s≤sh from hsh]
  have hC : 0≤jensenRadiusCoeff R := by unfold jensenRadiusCoeff; positivity
  linarith only [h,mul_le_mul_of_nonneg_left hgap hC,hal,show sl≤s from hsl]

end Borcea.FiniteExclusions
