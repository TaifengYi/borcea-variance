import Borcea.EndpointMiddleDrift300
import Mathlib.Algebra.Order.Chebyshev

namespace Borcea
open BorceaVariance MeasureTheory

/-- Deleting one common index costs at most exp(3/2) when the first
sequence has mean at most one and the second has mean square at most one. -/
private theorem deleted_first_second {m : ℕ} (A B : Fin m → ℝ)
    (hA : ∀ k, 0 ≤ A k) (hB : ∀ k, 0 ≤ B k) (ha : ∑ k, A k ≤ m)
    (hb : ∑ k, (B k)^2 ≤ m) (j : Fin m) :
    ∏ k ∈ Finset.univ.erase j, (A k * B k) ≤ Real.exp (3/2) := by
  let cost k := (A k-1)+((B k)^2-1)/2
  have hpt k : A k * B k ≤ Real.exp (cost k) := by
    have h₁ : A k ≤ Real.exp (A k-1) := by linarith only [Real.add_one_le_exp (A k-1)]
    have h₂ : B k ≤ Real.exp (((B k)^2-1)/2) := by
      nlinarith only [Real.add_one_le_exp (((B k)^2-1)/2),sq_nonneg (B k-1)]
    simpa only [cost,Real.exp_add] using (mul_le_mul h₁ h₂ (hB k) (Real.exp_pos _).le)
  have hsum : ∑ k, cost k ≤ 0 := by
    simp only [cost,Finset.sum_add_distrib,←Finset.sum_div,Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    linarith only [ha,hb]
  have he := Finset.sum_erase_add Finset.univ cost (Finset.mem_univ j)
  have h := Finset.prod_le_prod (s:=Finset.univ.erase j) (fun k _ => mul_nonneg (hA k) (hB k))
    (fun k _ => hpt k)
  rw [←Real.exp_sum] at h
  apply h.trans (Real.exp_le_exp.mpr _)
  have hj : -(3/2:ℝ) ≤ cost j := by dsimp only [cost]; linarith only [hA j,sq_nonneg (B j)]
  linarith only [hsum,he,hj]

theorem EndpointViolation.middle_critical_sum_norm {m : ℕ} (hm : 0<m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots) :
    ∑ k, ‖ζ k‖ ≤ m := by
  have hmp : 0<(m:ℝ) := by exact_mod_cast hm
  have h := critical_convex_average (by omega : 2≤m+1) z
    (convexOn_norm (convex_univ : Convex ℝ (Set.univ : Set ℂ)))
    (fun _ => Set.mem_univ _) (Set.mem_univ _) norm_zero
  rw [v.total,div_self (by positivity),←hζ] at h
  simpa only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,Multiset.map_coe,Multiset.sum_coe,
    List.map_ofFn,List.sum_ofFn,Function.comp_def,div_le_one hmp] using h

/-- Near the median, the deleted-factor bound decays whenever
`(1 + a - u) * sqrt s < 1`. It uses the first moment of the critical
points and their reciprocal second moment at the marked zero. -/
theorem EndpointViolation.middle_deleted_terminal {m : ℕ} (hm : 0<m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots)
    {u : ℝ} (hu : u ≤ a) :
    let q := reciprocalFamily a ζ
    let s := secondMoment q
    directMajorant q u 1 ≤ (m:ℝ)*s*(Real.exp (3/2)*((1+a-u)*Real.sqrt s)^(m-1)) := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let L := 1+a-u
  let r := Real.sqrt s
  let A k := ‖((a-u:ℝ):ℂ)-ζ k‖/L
  let B k := ‖q k‖/r
  have hmp : 0<(m:ℝ) := by exact_mod_cast hm
  have hL : 0<L := by dsimp only [L]; linarith only [hu]
  have hap := v.radius_pos
  have hfloor : 1/(1+a)^2 ≤ s := by
    have h := v.floor; rw [←hζ,v.mark_eq] at h
    simpa [s,q,secondMoment,QuadraticTangZhang.secondMoment,reciprocalFamily,List.sum_ofFn,
      Function.comp_def,Complex.normSq_eq_norm_sq,dist_eq_norm,←inv_pow] using h
  have hs : 0<s := (by positivity : 0<1/(1+a)^2).trans_le hfloor
  have hr : 0<r := Real.sqrt_pos.mpr hs
  have hcrit := v.middle_critical_sum_norm hm ζ hζ
  have ha : ∑ k, A k ≤ m := by
    dsimp only [A]
    rw [←Finset.sum_div,div_le_iff₀ hL]
    have h := Finset.sum_le_sum (s:=Finset.univ) fun k _ =>
      norm_sub_le ((a-u:ℝ):ℂ) (ζ k)
    simp only [Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hu),Finset.sum_add_distrib,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    dsimp only [L]; nlinarith only [h,hcrit]
  have hb : ∑ k, (B k)^2 ≤ m := by
    dsimp only [B,r]
    simp_rw [div_pow,Real.sq_sqrt hs.le]
    rw [←Finset.sum_div,div_le_iff₀ hs,sum_sq_eq_card_mul_secondMoment hm]
  have hne k : (a:ℂ)-ζ k ≠ 0 := by
    have hj : ζ k ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    have h := v.outside _ (Polynomial.isRoot_of_mem_roots hj)
    rw [v.mark_eq,dist_eq_norm] at h
    exact norm_pos_iff.mp (zero_lt_one.trans h)
  have fac k : ‖(1:ℂ)-(u:ℂ)*(1:ℂ)*q k‖ = (L*r)*(A k*B k) := by
    have h : (1:ℂ)-(u:ℂ)*(1:ℂ)*q k = (((a-u:ℝ):ℂ)-ζ k)*q k := by
      push_cast
      linear_combination reciprocal_product_identity a ζ hne k
    rw [h,norm_mul]
    dsimp only [A,B]; field_simp
  apply weighted_deleted_product_bound hm q (fun k => (1:ℂ)-(u:ℂ)*(1:ℂ)*q k)
  intro j
  rw [norm_prod]
  simp_rw [fac]
  rw [Finset.prod_mul_distrib,Finset.prod_const]
  simp only [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
  rw [mul_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_left (deleted_first_second A B (fun k => by dsimp [A]; positivity)
    (fun k => by dsimp [B]; positivity) ha hb j) (pow_nonneg (mul_nonneg hL.le hr.le) _)

/-- Near equality in the reciprocal radial floor forces the normalized
reciprocal lengths close to one and their directions close to the positive
axis. The direct primitive's drift bound excludes the entire bottom eighth
of the old mass scale on the degree-300 annulus. -/
theorem EndpointViolation.middle_strict_mass_floor_from300 {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : 1≤a) (hA : a≤6) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots) :
    9/8 < (1+a)^2*secondMoment (reciprocalFamily a ζ) := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let x j := (1+a)*‖q j‖
  let d j := ‖(a:ℂ)-ζ j‖/(1+a)
  let c j := (q j).re/‖q j‖
  let V := ∑ j, |x j-1|
  have hm0 : 0<m := by omega
  have hmp : 0<(m:ℝ) := by exact_mod_cast hm0
  have hap := v.radius_pos
  have hL : 0<1+a := by positivity
  have ne j : (a:ℂ)-ζ j ≠ 0 := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    have h := v.outside _ (Polynomial.isRoot_of_mem_roots hj)
    rw [v.mark_eq,dist_eq_norm] at h
    exact norm_pos_iff.mp (zero_lt_one.trans h)
  have qpos j : 0<‖q j‖ := norm_pos_iff.mpr (inv_ne_zero (ne j))
  have xd j : x j * d j=1 := by
    dsimp only [x,d,q,reciprocalFamily]; rw [norm_inv]
    field_simp [norm_ne_zero_iff.mpr (ne j)]
  have hcrit := v.middle_critical_sum_norm hm0 ζ hζ
  have hdU : ∑ j,d j ≤ m := by
    dsimp only [d]
    rw [←Finset.sum_div,div_le_iff₀ hL]
    have h := Finset.sum_le_sum (s:=Finset.univ) fun j _ => norm_sub_le (a:ℂ) (ζ j)
    simp only [Complex.norm_real,Real.norm_of_nonneg hap.le,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    nlinarith only [h,hcrit]
  have harm : 2*(m:ℝ) ≤ (∑ j,x j)+(∑ j,d j) := by
    have h := Finset.sum_le_sum (s:=Finset.univ) fun j _ => (show 2≤x j+d j by
      have xp : 0<x j := mul_pos hL (qpos j)
      apply (mul_le_mul_iff_right₀ xp).mp
      nlinarith only [xd j,sq_nonneg (x j-1)])
    simpa [Finset.sum_add_distrib,mul_comm] using h
  have xsum : (m:ℝ) ≤ ∑ j,x j := by linarith only [harm,hdU]
  by_contra! hbad
  change (1+a)^2*s ≤ 9/8 at hbad
  have hsq : ∑ j,(x j)^2 ≤ (9/8)*(m:ℝ) := by
    dsimp only [x]; simp_rw [mul_pow]; rw [←Finset.mul_sum,sum_sq_eq_card_mul_secondMoment hm0]
    change _*(↑m*s) ≤ _
    nlinarith only [mul_le_mul_of_nonneg_right hbad hmp.le]
  have hvar : ∑ j,(x j-1)^2 ≤ (m:ℝ)/8 := by
    simp_rw [show ∀j,(x j-1)^2=(x j)^2-2*x j+1 by intro j; ring]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    linarith only [xsum,hsq]
  have hX : (∑ j,x j) ≤ 17/16*(m:ℝ) := by
    have h := Finset.sum_le_sum (s:=Finset.univ) fun j _ =>
      (show 2*x j ≤ 1+(x j)^2 by linarith only [sq_nonneg (x j-1)])
    simp only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one] at h
    linarith only [h,hsq]
  have hV : V ≤ (9/25)*(m:ℝ) := by
    have cs := sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun j => |x j-1|)
    simp only [sq_abs,Finset.card_univ,Fintype.card_fin] at cs
    change V^2 ≤ (m:ℝ)*_ at cs
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
    nlinarith only [cs,mul_le_mul_of_nonneg_left hvar hmp.le,sq_nonneg (m:ℝ)]
  have xc j : x j*c j=(1+a)*(q j).re := by dsimp only [x,c]; field_simp [(qpos j).ne']
  have hc j : (1+a)*d j-‖ζ j‖ ≤ a*c j := by
    have h := Complex.re_le_norm (-(ζ j*q j))
    rw [Complex.neg_re,norm_neg,norm_mul,reciprocal_product_identity a ζ ne j,
      Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im] at h
    have hn : ‖(a:ℂ)-ζ j‖*‖q j‖=1 := by dsimp only [q,reciprocalFamily]; rw [norm_inv,mul_inv_cancel₀ (norm_ne_zero_iff.mpr (ne j))]
    dsimp only [d,c]; rw [mul_div_cancel₀ _ hL.ne']
    apply (mul_le_mul_iff_right₀ (qpos j)).mp
    rw [show ‖q j‖*(a*((q j).re/‖q j‖))=a*(q j).re by field_simp [(qpos j).ne']]
    change -(a*(q j).re-0*(q j).im-1) ≤ _ at h
    nlinarith only [h,hn]
  have hproj := Finset.sum_le_sum (s:=Finset.univ) fun j _ => hc j
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum] at hproj
  have hcl : 7/8*(m:ℝ) ≤ ∑ j,c j := by
    apply (mul_le_mul_iff_right₀ hap).mp
    have dL : 15/16*(m:ℝ) ≤ ∑ j,d j := by linarith only [harm,hX]
    nlinarith only [hproj,hcrit,mul_le_mul_of_nonneg_left dL hL.le,mul_le_mul_of_nonneg_right ha hmp.le]
  have hup j : c j ≤ (1+a)*(q j).re+|x j-1| := by
    have hcn : |c j| ≤ 1 := by
      dsimp only [c]; rw [abs_div,abs_of_pos (qpos j),div_le_one (qpos j)]
      exact Complex.abs_re_le_norm _
    have b : (1-x j)*c j ≤ |x j-1| := (le_abs_self ((1-x j)*c j)).trans (by
      rw [abs_mul,abs_sub_comm 1 (x j)]
      exact mul_le_of_le_one_right (abs_nonneg _) hcn)
    linarith only [xc j,b]
  have hcu := Finset.sum_le_sum (s:=Finset.univ) fun j _ => hup j
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at hcu
  change _ ≤ (1+a)*(∑ j,(q j).re)+V at hcu
  have hμ := v.middle_drift_lt_from300 hm ha hA ζ hζ
  change (∑ j,(q j).re)/(m:ℝ) < 17/32*a*s at hμ
  have hR := (div_lt_iff₀ hmp).mp hμ
  have hfrac : (1+a)*(17/32*a*s) ≤ 459/896 := by
    apply (mul_le_mul_iff_right₀ hL).mp
    nlinarith only [mul_le_mul_of_nonneg_left hbad hap.le,hA]
  nlinarith only [hcl,hcu,hV,mul_le_mul_of_nonneg_right hfrac hmp.le,
    mul_le_mul_of_nonneg_left hR.le hL.le,hmp]

end Borcea
