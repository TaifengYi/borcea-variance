import Borcea.EndpointBridgeRatioFloors
import Borcea.EndpointInnerStagePhysics
import Borcea.EndpointInnerStageLateLog
import Borcea.EndpointInnerSignedHighIntegral

namespace Borcea
open BorceaVariance InnerRatioGrid InnerSignedAnnulus.High

theorem EndpointViolation.inner_stage_coordinates {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 21/200≤a) (hA : a≤19/50)
    (hdr : a*secondMoment (reciprocalFamily a ζ)/6≤(mean (reciprocalFamily a ζ)).re) :
    let q := reciprocalFamily a ζ
    let s := secondMoment q
    ∃r : ℝ, 1/6≤r ∧ r≤9/10 ∧ (mean q).re=r*a*s ∧ 369/500≤s ∧ s≤1 ∧
      ∀ A : ℝ,a≤A→A≤6/25→1-A^2≤s := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let μ := (mean q).re
  let ρ := μ/(a*s)
  have hp := v.radius_pos
  have hm0 : 0<m := by omega
  have hmp : 0<(m:ℝ) := by exact_mod_cast hm0
  have hM : (299:ℝ)≤m := by exact_mod_cast hm
  have hfar j : 1<‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
  have hs1 : s≤1 := (secondMoment_reciprocal_lt_one hm0 a ζ hfar).le
  have hfloor := v.floor;rw [←hζ,v.mark_eq] at hfloor
  have hs : 0<s := lt_of_lt_of_le (by positivity : 0<1/(1+a)^2) (by
    simpa [q,s,secondMoment,QuadraticTangZhang.secondMoment,reciprocalFamily,List.sum_ofFn,
      Function.comp_def,Complex.normSq_eq_norm_sq,dist_eq_norm,←inv_pow] using hfloor)
  have hρ : μ=ρ*a*s := by dsimp [ρ];field_simp
  have hρlo : 1/6≤ρ := (le_div_iff₀ (mul_pos hp hs)).mpr (by change a*s/6≤μ at hdr;linarith only [hdr])
  have hc := v.subunit_drift_lt_from300 (by omega) (by linarith only [ha]) (by linarith only [hA]) ζ hζ
  change μ<subunitDriftBound a*a*s at hc
  have hρc : ρ≤subunitDriftBound a := (div_le_iff₀ (mul_pos hp hs)).mpr (by nlinarith only [hc])
  have hρhi : ρ≤9/10 := hρc.trans (by unfold subunitDriftBound;split_ifs <;>norm_num)
  have hsL (u : ℝ) (hh : ρ≤u) : μ≤u*a*s := by
    nlinarith only [hρ,mul_le_mul_of_nonneg_right hh (mul_nonneg hp.le hs.le)]
  have hsf : (369/500:ℝ)≤s := by
    by_cases hQ : a≤1/4
    · have H := v.ratio_second_moment_floor hm0 ζ hζ hQ (u:=9/10) (t:=86/100)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hsL _ hρhi)
      change (86/100:ℝ)^2≤s at H
      linarith only [H]
    · have h87 : ρ≤7/8 := hρc.trans (by unfold subunitDriftBound;rw [if_neg hQ];split_ifs <;>norm_num)
      have H := v.ratio_second_moment_floor hm0 ζ hζ hA (u:=7/8) (t:=86/100)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hsL _ h87)
      change (86/100:ℝ)^2≤s at H
      linarith only [H]
  have small (A : ℝ) (hB : a≤A) (h24 : A≤6/25) : 1-A^2≤s := by
    have H := v.inner_reciprocal_moment (by omega) (hB.trans h24) ζ hζ
    have hlog := (Real.le_log_iff_exp_le (by positivity : 0<(m:ℝ)+1)).mpr
      (Real.exp_one_lt_three.le.trans (by linarith only [hM]))
    have hle := Real.log_le_sub_one_of_pos (by positivity : 0<1+a^2)
    change _≤(m:ℝ)*(s-1+Real.log (1+a^2)) at H
    apply (mul_le_mul_iff_right₀ hmp).mp
    nlinarith only [hlog,H,mul_le_mul_of_nonneg_left hle hmp.le,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hB 2) hmp.le]
  exact ⟨ρ,hρlo,hρhi,hρ,hsf,hs1,small⟩

theorem EndpointViolation.inner_stage_integral_row {m : ℕ} (hm : 1000≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (b : Row) {r : ℝ} {S L K D : ℚ} (hb : b.radius.Contains a)
    (hA : (b.radius.hi:ℝ)≤19/50) (hr : b.ratio.Contains r)
    (hR : (mean (reciprocalFamily a ζ)).re=r*a*secondMoment (reciprocalFamily a ζ))
    (hY : b.mass.Contains (a^2*((m:ℝ)*secondMoment (reciprocalFamily a ζ))))
    (hS : (S:ℝ)≤secondMoment (reciprocalFamily a ζ))
    (hs1 : secondMoment (reciprocalFamily a ζ)≤1) (hr0 : 0≤r)
    (hD : 0≤(D:ℝ)) (hd : 2*(mean (reciprocalFamily a ζ)).re-a≤(D:ℝ))
    (hbudget : (K:ℝ)≤1-2/31-1/1000-(D:ℝ))
    (cert : InnerSignedAnnulus.High.Covered b S L K)
    (hlevel : L=17/5 ∨ (L=9/2 ∧ 7/25≤a ∧ r≤1/2)) : False := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let C := ‖(a:ℂ)*mean q*jointProduct (fun j=>z (i.succAbove j)) q‖
  have hmR : (1000:ℝ)≤m := by exact_mod_cast hm
  have hroot : 31≤Real.sqrt ((m:ℝ)+1) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith only [hmR])
  have he : Real.exp (17/5:ℝ)≤31 := by
    have H := FockArithmetic.expUp_sound (17/5) (by norm_num)
    have HC : FockArithmetic.expUp (17/5)≤31 := by decide +kernel
    exact (show Real.exp (17/5:ℝ)≤(FockArithmetic.expUp (17/5):ℝ) by simpa using H).trans (by exact_mod_cast HC)
  have fl := stage_origin_floor (by omega) v ζ hζ (by norm_num) hroot he (le_refl C) (by linarith only [hb.2,hA])
  have hlog : Real.log ‖originProduct q a 1‖≤-(L:ℝ) := by
    rcases hlevel with e|⟨e,hlo,hhalf⟩
    · rw [e];push_cast;exact fl.1
    · rw [e];push_cast
      apply v.inner_stage_late_log hm ζ hζ hlo (by linarith only [hb.2,hA])
      have h := mul_le_mul hhalf hs1 (QuadraticTangZhang.secondMoment_nonneg q) (by norm_num : (0:ℝ)≤1/2)
      nlinarith only [hR,mul_le_mul_of_nonneg_right h v.radius_pos.le]
  obtain ⟨d,N,heq,hy,hr',hg⟩ := cert _ _ hY hr
  have hin : d.radius.Contains a := heq ▸ hb
  have hA1 : (d.radius.hi:ℝ)<1 := heq ▸ (by linarith only [hA])
  have hi := integral_sound (by omega) v ζ hζ d hin hA1 hr' hy hg hS rfl hR hlog
  have c := v.affine_mark_core (by omega) ζ hζ hD hd
  change C≤(D:ℝ)+1/Real.sqrt ((m:ℝ)+1)+1/(m:ℝ) at c
  linarith only [fl.2,hi,c,hbudget,one_div_le_one_div_of_le (by norm_num : (0:ℝ)<31) hroot,
    one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1000) hmR]

end Borcea

