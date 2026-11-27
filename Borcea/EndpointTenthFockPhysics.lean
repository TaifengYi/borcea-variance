import Borcea.EndpointTenthFiniteRadius
import Borcea.EndpointTenthReciprocalDefect
import Borcea.EndpointTenthAngularProduct
import Borcea.LargeAngularClosureDrift

namespace Borcea
open BorceaVariance ComplexConjugate

/-- Normalized parameters for the high-angular Fock test on the tenth disk. -/
theorem EndpointViolation.tenth_fock_parameters {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : a≤1/10) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    let q := reciprocalFamily a ζ
    let I := (∑j,(q j).im^2)/(m:ℝ)
    let μ := mean q
    let ρ := μ.re/a
    let b := |μ.im|/a
    let X := (m:ℝ)*a^2
    1221≤m ∧ 12≤X ∧ 0≤I ∧ I≤1 ∧ I/(22/10)≤ρ ∧ ρ≤1 ∧ 0≤b ∧ b≤9 ∧
      (99/100)*(m:ℝ)≤∑j,‖q j‖^2 ∧
      a*max 0 (Real.sqrt ((1-ρ)^2+b^2)-2*ρ/9)≤(∑j,|‖z j‖-1|)/((m:ℝ)+1) := by
  let q := reciprocalFamily a ζ
  let I := (∑j,(q j).im^2)/(m:ℝ)
  let μ := mean q
  let ρ := μ.re/a
  let b := |μ.im|/a
  let mass := (m:ℝ)*a^2
  let J := ∑j,(q j).im^2
  let W := ∑j,‖q j‖^2
  let Ω := (∑j,|‖z j‖-1|)/((m:ℝ)+1)
  have hp := v.radius_pos
  have hm1 : 1221≤m := by
    by_contra! hsmall
    exact (v.tenth_radius_gt_through1221 hm (by omega)).not_ge ha
  have hmR : 1221≤(m:ℝ) := by exact_mod_cast hm1
  have hmP : 0<(m:ℝ) := by positivity
  have hJ : J=(m:ℝ)*I := by dsimp only [J,I]; field_simp
  have hJ0 : 0≤J := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hI0 : 0≤I := div_nonneg hJ0 hmP.le
  obtain ⟨hW1,_,hMr,hang,_,_,_⟩ := v.gaussian_reciprocal_moments (by omega : 0<m) ζ hζ
  change W≤m at hW1
  change a*J≤2*(1+a)*(∑j,q j).re at hang
  change 0≤(∑j,q j).re at hMr
  have hI1 : I≤1 := by
    apply (div_le_one hmP).mpr
    refine le_trans (Finset.sum_le_sum fun j _=>?_) hW1
    calc (q j).im^2 = |(q j).im|^2 := (sq_abs _).symm
         _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
  have Hm : (∑j,q j).re=(m:ℝ)*μ.re := by rw [sum_eq_card_mul_mean (by omega : 0<m)]; simp [μ]
  have hρ : μ.re=ρ*a := by dsimp only [ρ]; field_simp
  have hb : |μ.im|=b*a := by dsimp only [b]; field_simp
  have hb0 : 0≤b := div_nonneg (abs_nonneg _) hp.le
  have hρ0 : 0≤ρ := div_nonneg (by rw [Hm] at hMr; exact nonneg_of_mul_nonneg_right hMr hmP) hp.le
  have hρL : I/(22/10)≤ρ := by
    rw [hJ,Hm,hρ] at hang
    have hpos := mul_pos hmP hp
    apply (mul_le_mul_iff_left₀ hpos).mp
    nlinarith only [hang,mul_le_mul_of_nonneg_right ha (mul_nonneg hpos.le hρ0)]
  have hs := secondMoment_reciprocal_lt_one (by omega : 0<m) a ζ (fun j=>by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj))
  have hdr := v.normalized_drift_lt_half hm (by linarith) ζ hζ
  change μ.re<a*secondMoment q at hdr
  have hρU : ρ≤1 := (div_le_one hp).mpr (hdr.le.trans (mul_le_of_le_one_right hp.le hs.le))
  have hb9 : b≤9 := by
    apply (div_le_iff₀ hp).mpr
    exact (Complex.abs_im_le_norm _).trans (v.median_small_reciprocal (by omega) ha ζ hζ)
  have hlog : 7≤Real.log ((m:ℝ)+1) := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    have hh := pow_le_pow_left₀ (Real.exp_pos 1).le (show Real.exp 1≤272/100 by linarith [Real.exp_one_lt_d9]) 7
    rw [←Real.exp_nat_mul] at hh
    norm_num at hh; linarith
  have hmom := v.inner_reciprocal_moment (by omega) (by linarith) ζ hζ
  change _≤(m:ℝ)*(secondMoment q-1+Real.log (1+a^2)) at hmom
  have hl := Real.log_le_sub_one_of_pos (by positivity : 0<1+a^2)
  have hmass : 12≤mass := by
    dsimp only [mass]
    nlinarith only [hmom,hlog,mul_le_mul_of_nonneg_left hl hmP.le,mul_le_mul_of_nonneg_left hs.le hmP.le]
  have hWs : W=(m:ℝ)*secondMoment q := sum_sq_eq_card_mul_secondMoment (by omega : 0<m) q
  have hW : 99/100*(m:ℝ)≤W := by
    nlinarith only [hWs,hmom,hlog,mul_le_mul_of_nonneg_left hl hmP.le,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le ha 2) hmP.le]
  have hΩ : 0≤Ω := div_nonneg (Finset.sum_nonneg (fun _ _=>abs_nonneg _)) (by positivity)
  have hn : ‖(a:ℂ)-conj μ‖=a*Real.sqrt ((1-ρ)^2+b^2) := by
    have hr := Real.sq_sqrt (by positivity : 0≤(1-ρ)^2+b^2)
    have h := Complex.sq_norm ((a:ℂ)-conj μ)
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.conj_re,Complex.conj_im,zero_sub,neg_neg,hρ] at h
    have hi : μ.im^2=(b*a)^2 := by rw [←hb,sq_abs]
    nlinarith only [h,hi,congrArg (fun t : ℝ=>a^2*t) hr,
      norm_nonneg ((a:ℂ)-conj μ),mul_nonneg hp.le (Real.sqrt_nonneg ((1-ρ)^2+b^2))]
  have hmargin := v.small_reciprocal_centroid_quadratic hm ha ζ hζ
  change ‖(a:ℂ)-conj μ‖ ≤ Ω+2*a*μ.re/(1-a) at hmargin
  rw [hn,hρ] at hmargin
  have hbnd : 2*a*(ρ*a)/(1-a)≤a*(2*ρ/9) := by
    rw [div_le_iff₀ (by linarith : 0<1-a)]
    nlinarith only [mul_le_mul_of_nonneg_left ha (mul_nonneg hp.le hρ0)]
  refine ⟨hm1,hmass,hI0,hI1,hρL,hρU,hb0,hb9,hW,?_⟩
  change a*max 0 (Real.sqrt ((1-ρ)^2+b^2)-2*ρ/9)≤Ω
  rw [mul_max_of_nonneg _ _ hp.le,mul_zero]
  exact max_le hΩ (by linarith only [hmargin,hbnd])

end Borcea
