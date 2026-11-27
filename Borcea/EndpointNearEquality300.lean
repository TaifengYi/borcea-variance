import Borcea.EndpointRadialTail

namespace Borcea
open BorceaVariance

private theorem annular_gap {a t g : ℝ} (ha : 2 ≤ a) (hA : a ≤ 6) (ht : 0 ≤ t)
    (hgap : (a*t)^2 ≤ (8*a+4)*g) (htail : 1-t-a*t^2/8 ≤ g) :
    1/298+a*t/17 ≤ g := by
  let w := a*t
  let U := a/2+1/3
  have hw0 : 0 ≤ w := mul_nonneg (by linarith) ht
  have hU : 0 ≤ U := by dsimp [U]; linarith
  change w^2 ≤ _ at hgap
  by_cases h : U ≤ w
  · have hdiff : (a/34+5/51) ≤ w-(8*a+4)/17 := by dsimp [U] at h; linarith
    have hprod := mul_le_mul h hdiff (show 0 ≤ a/34+5/51 by linarith) hw0
    dsimp only [U] at hprod
    change 1/298+w/17 ≤ g
    apply (mul_le_mul_iff_right₀ (show 0<8*a+4 by linarith)).mp
    nlinarith only [hgap,hprod,ha,sq_nonneg a]
  · have hh := pow_le_pow_left₀ hw0 (le_of_not_ge h) 2
    have hmul := mul_le_mul_of_nonneg_left (le_of_not_ge h) (show 0 ≤ a by linarith)
    have hcross := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hA)
    have hcalc : a*(1/298+w/17) ≤ a*(1-t-a*t^2/8) := by
      dsimp only [U,w] at *
      nlinarith only [hh,hmul,le_of_not_ge h,hcross,ha,hA]
    exact ((mul_le_mul_iff_right₀ (show 0<a by linarith)).mp hcalc).trans htail

/-- In degrees at least 300 a violating marked radius between two and six
has mean absolute radial deviation exceeding one quarter of a times the
reciprocal second moment. -/
theorem EndpointViolation.two_to_six_deviation_gt_from300 {m : ℕ} (hm : 299 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : 2 ≤ a) (hA : a ≤ 6) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ) = (rootPoly z).derivative.roots) :
    a*secondMoment (reciprocalFamily a ζ)/4 < (∑ j, |‖z j‖-1|)/((m:ℝ)+1) := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let t := Real.sqrt s
  let K := factorMean q a 1
  let g := 1-K
  let D := (∑ j,|‖z j‖-1|)/((m:ℝ)+1)
  let M := ∏ j,‖z j‖
  let γ := g-K/((m:ℝ)-1)
  have hm0 : 0 < m := by omega
  have hmR : 299 ≤ (m:ℝ) := by exact_mod_cast hm
  have hap := v.radius_pos
  have hfar (j : Fin m) : 1 < ‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [← hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
  have hs : s ≤ 1 := (secondMoment_reciprocal_lt_one hm0 a ζ hfar).le
  have hs0 : 0 ≤ s := QuadraticTangZhang.secondMoment_nonneg q
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hts : t^2 = s := Real.sq_sqrt hs0
  have ht1 : t ≤ 1 := by nlinarith only [hs,hts,sq_nonneg (t-1)]
  have hK0 : 0 ≤ K := factorMean_nonneg q a 1
  have hM0 : 0 ≤ M := Finset.prod_nonneg fun j _ => norm_nonneg _
  have hM : M ≤ 4/5 := by
    have h := unmarked_product_exterior (by omega : 2 ≤ m+1) z i 0 (by simpa using v.total)
    simp only [dist_zero_right] at h
    have hprod := Finset.mul_prod_erase Finset.univ (fun j => ‖z j‖) (Finset.mem_univ i)
    have hval := (hprod ▸ mul_le_mul_of_nonneg_left h (norm_nonneg (z i)))
    rw [v.mark_eq,Complex.norm_real,Real.norm_of_nonneg hap.le,show 1-a=-(a-1) by ring,
      Real.exp_neg,←div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)] at hval
    have hlin : a ≤ (4/5)*Real.exp (a-1) := by
      have he := Real.quadratic_le_exp_of_nonneg (show 0 ≤ a-1 by linarith)
      nlinarith only [he,ha,sq_nonneg (a-2)]
    exact (mul_le_mul_iff_left₀ (Real.exp_pos _)).mp (hval.trans hlin)
  by_contra! hdev
  change D ≤ a*s/4 at hdev
  have hgap := v.factor_gap_of_small_deviation hm0 ζ hζ hdev
  change a^2*s ≤ (8*a+4)*g at hgap
  have htail := v.factor_le_root_mass_radial hm0 ζ hζ
  change K ≤ t+D/2 at htail
  have haT := annular_gap ha hA ht0 (by simpa [mul_pow,hts] using hgap)
    (by dsimp only [g]; rw [hts]; linarith only [hdev,htail])
  have hK1 : K ≤ 1 := by dsimp only [g] at haT; nlinarith only [haT,mul_nonneg hap.le ht0]
  have hdel : K/((m:ℝ)-1) ≤ 1/298 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hγ : a*t/17 ≤ γ := by dsimp only [γ]; linarith
  have hfloor : 1/(1+a)^2 ≤ s := by
    have h := v.floor
    rw [← hζ,v.mark_eq] at h
    simpa [s,q,secondMoment,QuadraticTangZhang.secondMoment,reciprocalFamily,List.sum_ofFn,
      Function.comp_def,Complex.normSq_eq_norm_sq,dist_eq_norm,← inv_pow] using h
  have hrt : 1 ≤ (1+a)*t := by
    have h := (div_le_iff₀ (by positivity : 0 < (1+a)^2)).mp hfloor
    apply (sq_le_sq₀ (by norm_num) (mul_nonneg (by linarith) ht0)).mp
    rw [mul_pow,hts]; nlinarith only [h]
  have hat : 2/3 ≤ a*t := by
    nlinarith only [hrt,mul_nonneg (sub_nonneg.mpr ha) ht0]
  have hγp : 0 < γ := by linarith
  have hK : K ≤ 24/25 := by dsimp only [g] at haT; linarith
  have hp : K^m ≤ 1/100 := by
    calc K^m ≤ (24/25:ℝ)^m := pow_le_pow_left₀ hK0 hK m
         _ ≤ (24/25:ℝ)^120 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
         _ ≤ 1/100 := by norm_num
  have hr : ‖mean q‖ ≤ 1 := QuadraticTangZhang.norm_meanComplex_le_one hm0 q hs
  have hcoef : (m:ℝ)/((m:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  let C := ((m:ℝ)/((m:ℝ)+1))*(M*‖mean q‖*t^m)
  have hmid : C ≤ M*t^m := by
    dsimp only [C]
    exact (mul_le_of_le_one_left (by positivity) hcoef).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hM0 hr) (pow_nonneg ht0 _))
  have hmidM : C ≤ M := hmid.trans (mul_le_of_le_one_right hM0 (pow_le_one₀ ht0 ht1))
  have htest := direct_linear_physical_test (by omega : 2≤m) z i v.mark_eq v.simple ζ hζ
    (le_refl K) hγp (le_refl M)
  change 1 ≤ K^m+C+a^2*s/(γ^2*((m:ℝ)+1)) at htest
  have budget {b : ℝ} (hbp : 0 < b) (hb : b*(a*t) ≤ γ) :
      a^2*s/(γ^2*((m:ℝ)+1)) ≤ 1/(300*b^2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hγ2 := pow_le_pow_left₀ (mul_nonneg hbp.le (mul_nonneg hap.le ht0)) hb 2
    rw [mul_pow,mul_pow,hts] at hγ2
    nlinarith only [hγ2,mul_le_mul_of_nonneg_left hmR (sq_nonneg γ)]
  by_cases hsmall : s ≤ 24/25
  · have hroot : t ≤ 49/50 := by nlinarith only [hts,hsmall,sq_nonneg (t-49/50)]
    have hpow : t^m ≤ 1/100 := by
      calc t^m ≤ (49/50:ℝ)^m := pow_le_pow_left₀ ht0 hroot m
           _ ≤ (49/50:ℝ)^240 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
           _ ≤ 1/100 := by norm_num
    have hb := budget (b:=1/17) (by norm_num) (by linarith only [hγ])
    linarith only [htest,hp,hb,hmid,mul_le_of_le_one_left (pow_nonneg ht0 m) (hM.trans (by norm_num)),hpow]
  have hsL : 24/25 ≤ s := le_of_not_ge hsmall
  by_cases hD : 1/10 ≤ D
  · have hrad := radial_product_exponential (by omega : 0<m+1) (fun j => ‖z j‖)
      (fun j => norm_nonneg _) v.total
    push_cast at hrad
    change M^2 ≤ Real.exp (-((m:ℝ)+1)*D^2/2) at hrad
    have hωsq := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/10) hD 2
    have he := Real.quadratic_le_exp_of_nonneg (show 0≤((m:ℝ)+1)*D^2/2 by positivity)
    have harg : 3/2 ≤ ((m:ℝ)+1)*D^2/2 := by
      nlinarith only [mul_le_mul (show (300:ℝ) ≤ (m:ℝ)+1 by linarith) hωsq (by norm_num) (by positivity)]
    rw [show -((m:ℝ)+1)*D^2/2 = -(((m:ℝ)+1)*D^2/2) by ring,Real.exp_neg,
      ←one_div,le_div_iff₀ (Real.exp_pos _)] at hrad
    have hexp : 7/2 ≤ Real.exp (((m:ℝ)+1)*D^2/2) := by
      nlinarith only [he,harg,sq_nonneg (((m:ℝ)+1)*D^2/2-3/2)]
    have hMrad : M ≤ 11/20 := by
      nlinarith only [hrad,mul_le_mul_of_nonneg_left hexp (sq_nonneg M),sq_nonneg (M-11/20)]
    have hgs : 9/100*(a*t) ≤ γ := by
      have hh := mul_le_mul_of_nonneg_left hsL (sq_nonneg a)
      have hu : (8*a+4) ≤ 10*a := by linarith
      have hgp : 0 ≤ g := sub_nonneg.mpr hK1
      have hga : 96/1000*a ≤ g := by
        apply (mul_le_mul_iff_right₀ hap).mp
        nlinarith only [hh,hgap,mul_le_mul_of_nonneg_right hu hgp]
      dsimp only [γ]
      nlinarith only [hga,hdel,ha,mul_le_of_le_one_right hap.le ht1]
    have hb := budget (b:=9/100) (by norm_num) hgs
    linarith only [htest,hp,hb,hmidM,hMrad]
  · have hc := (Complex.re_le_norm (∑ j,z j)).trans (norm_sum_le_radial_deviation z v.median)
    have hcD := (div_le_div_of_nonneg_right hc (by positivity : 0≤(m:ℝ)+1)).trans (le_of_not_ge hD)
    have hfg := v.factor_gap_centroid hm0 ζ hζ
    change a^2*s ≤ 2*a*((∑ j,z j).re/((m:ℝ)+1))+(4*a+2)*g at hfg
    have hgs : 3/20*(a*t) ≤ γ := by
      have hh := mul_le_mul_of_nonneg_left hsL (sq_nonneg a)
      have hu : 4*a+2 ≤ 5*a := by linarith
      have hg0 : 0 ≤ g := sub_nonneg.mpr hK1
      have hga : 4/25*a ≤ g := by
        apply (mul_le_mul_iff_right₀ hap).mp
        nlinarith only [hh,hfg,mul_le_mul_of_nonneg_right hu hg0,
          mul_le_mul_of_nonneg_left hcD hap.le,mul_nonneg (sub_nonneg.mpr ha) hap.le]
      dsimp only [γ]
      nlinarith only [hga,hdel,ha,mul_le_of_le_one_right hap.le ht1]
    have hb := budget (b:=3/20) (by norm_num) hgs
    linarith only [htest,hp,hb,hmidM,hM]

end Borcea
