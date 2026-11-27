import Borcea.EndpointUniformNearEquality

namespace Borcea
open BorceaVariance

private theorem compact_deviation_of_budget {m : ℕ} (hm : 299 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    {A T : ℝ} (ha : 1/1000 ≤ a) (hA : a ≤ A) (hT : 8*A^2+20*A+4016 ≤ T)
    (hsize : 10000*T^2 ≤ m) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ) = (rootPoly z).derivative.roots) :
    a*secondMoment (reciprocalFamily a ζ)/4 <
      (∑ j, |‖z j‖-1|)/((m:ℝ)+1) := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let M := ∏ j, ‖z j‖
  let r := ‖mean q‖
  let K := factorMean q a 1
  let g := 1-K
  have hm0 : 0 < m := by omega
  have hmR0 : 0 < (m:ℝ) := by exact_mod_cast hm0
  have hfar (j : Fin m) : 1 < ‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
  have hs : s < 1 := secondMoment_reciprocal_lt_one hm0 a ζ hfar
  have hs0 : 0 ≤ s := QuadraticTangZhang.secondMoment_nonneg q
  have hf : 1/(1+a)^2 ≤ s := by
    have h := v.floor
    rw [← hζ,v.mark_eq] at h
    simpa [s,q,secondMoment,QuadraticTangZhang.secondMoment,reciprocalFamily,List.sum_ofFn,
      Function.comp_def,Complex.normSq_eq_norm_sq,dist_eq_norm,← inv_pow] using h
  have ha0 := v.radius_pos
  have hden : 0 < (1+a)^2 := sq_pos_of_pos (by linarith)
  have hs1 := (div_le_iff₀ hden).mp hf
  have hTmin : 1000 ≤ T := by nlinarith only [hT,hA,ha0,sq_nonneg A]
  have hT0 : 0 < T := by linarith
  by_contra! hdev
  have hgap := v.factor_gap_of_small_deviation hm0 ζ hζ hdev
  change a^2*s ≤ (8*a+4)*g at hgap
  have hgp : 0 < g := pos_of_mul_pos_right
    ((mul_pos (sq_pos_of_pos ha0) ((one_div_pos.mpr hden).trans_le hf)).trans_le hgap)
    (by linarith)
  have hbound : (8*a+4)*(1+a)^2 ≤ T*a := by
    have ha2 := pow_le_pow_left₀ ha0.le hA 2
    nlinarith only [ha,mul_le_mul_of_nonneg_right ha2 ha0.le,
      mul_le_mul_of_nonneg_right hA ha0.le,mul_le_mul_of_nonneg_right hT ha0.le]
  have hscaled : a ≤ T*g := by
    apply (mul_le_mul_iff_right₀ ha0).mp
    nlinarith only [mul_le_mul_of_nonneg_left hs1 (sq_nonneg a),
      mul_le_mul_of_nonneg_right hgap hden.le,mul_le_mul_of_nonneg_right hbound hgp.le]
  have hK : 0 ≤ K := factorMean_nonneg q a 1
  have htest := FiniteExclusions.uniform_unit_product hm0 (le_refl m) z i v.mark_eq v.simple
    ζ hζ (fun j => (hfar j).le) hK (sub_pos.mp hgp) (le_refl K) (le_refl M) hs.le
  have hjoint := v.joint_deficit_gt hm ζ hζ
  change 1/4096 < 1-M*r at hjoint
  have hprod : M*r*s^(m/2) ≤ M*r := mul_le_of_le_one_right
    (mul_nonneg (Finset.prod_nonneg fun j _ => norm_nonneg _) (norm_nonneg _))
    (pow_le_one₀ hs0 hs.le)
  have hpow : K^m ≤ 1/10000 := by
    have he : K ≤ Real.exp (-g) := by dsimp [g]; linarith [Real.add_one_le_exp (-(1-K))]
    have hp := pow_le_pow_left₀ hK he m
    rw [←Real.exp_nat_mul,mul_neg,Real.exp_neg] at hp
    apply hp.trans
    rw [inv_eq_one_div,one_div_le_one_div (Real.exp_pos _) (by norm_num)]
    have hTg : 1/1000 ≤ T*g := ha.trans hscaled
    have hTa : 1 ≤ T*(T*g) := by
      have ht := mul_le_mul hTmin hTg (by norm_num) hT0.le
      norm_num at ht; exact ht
    nlinarith only [Real.add_one_le_exp ((m:ℝ)*g),hTa,
      mul_le_mul_of_nonneg_right hsize hgp.le]
  have hrem : a^2/(((m:ℝ)+1)*g^2) ≤ 1/10000 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [pow_le_pow_left₀ ha0.le hscaled 2,
      mul_le_mul_of_nonneg_right hsize (sq_nonneg g),sq_nonneg g]
  change 1 ≤ K^m+M*r*s^(m/2)+a^2/(((m:ℝ)+1)*g^2) at htest
  linarith only [htest,hjoint,hpow,hprod,hrem]

/-- On the bounded annulus a violating median configuration must have
ordinary radial deviation exceeding a quarter of its scaled reciprocal mass. -/
theorem EndpointViolation.compact_deviation_gt {m : ℕ} (hm : 10^14 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : 1/1000 ≤ a) (hA : a ≤ 100) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ) = (rootPoly z).derivative.roots) :
    a*secondMoment (reciprocalFamily a ζ)/4 <
      (∑ j, |‖z j‖-1|)/((m:ℝ)+1) := by
  apply compact_deviation_of_budget (by norm_num at hm; omega) v ha hA
    (T:=90000) (by norm_num) _ ζ hζ
  exact (by norm_num : (10000:ℝ)*90000^2 ≤ 10^14).trans (by exact_mod_cast hm)

/-- The degree estimate on the annulus ending at the exterior radius six. -/
theorem EndpointViolation.six_deviation_gt {m : ℕ} (hm : 2*10^11 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : 1/1000 ≤ a) (hA : a ≤ 6) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ) = (rootPoly z).derivative.roots) :
    a*secondMoment (reciprocalFamily a ζ)/4 <
      (∑ j, |‖z j‖-1|)/((m:ℝ)+1) := by
  apply compact_deviation_of_budget (by norm_num at hm; omega) v ha hA
    (T:=4450) (by norm_num) _ ζ hζ
  exact (by norm_num : (10000:ℝ)*4450^2 ≤ 2*10^11).trans (by exact_mod_cast hm)

end Borcea
