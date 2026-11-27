import Borcea.EndpointTenthSignedPrimitive
import Borcea.AngularDisk
import Borcea.EndpointSignedModerate

namespace Borcea
open BorceaVariance MeasureTheory Set

private theorem factor_log_lower {R x : ℝ} (hR0 : 0<R) (hR1 : R≤1) (hR : R≤x) :
    x-1-(x-1)^2/(2*R) ≤ Real.log x := by
  let f (t : ℝ) := t-1-(t-1)^2/(2*R)-Real.log t
  have hd {t : ℝ} (ht : 0<t) :
      HasDerivAt f ((t-1)*(R-t)/(R*t)) t := by
    have h := (hasDerivAt_id t).sub_const 1
    apply ((h.sub ((h.fun_pow 2).div_const (2*R))).sub (Real.hasDerivAt_log ht.ne')).congr_deriv
    dsimp; field_simp; ring
  have hbase : f 1=0 := by simp [f]
  have cont {S : Set ℝ} (hS : ∀t∈S,0<t) : ContinuousOn f S :=
    fun t ht => (hd (hS t ht)).continuousAt.continuousWithinAt
  have diff {S : Set ℝ} (hS : ∀t∈S,0<t) : DifferentiableOn ℝ f (interior S) :=
    fun t ht => (hd (hS t (interior_subset ht))).differentiableAt.differentiableWithinAt
  have hval : f x ≤ f 1 := by
    by_cases h1 : 1≤x
    · have hS (t : ℝ) (ht : t∈Icc 1 x) : 0<t := by linarith only [ht.1]
      have hA : AntitoneOn f (Icc 1 x) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (cont hS) (diff hS)
        intro t ht
        have ht' := interior_subset ht
        rw [(hd (hS t ht')).deriv]
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht'.1)
          (sub_nonpos.mpr (hR1.trans ht'.1))) (mul_nonneg hR0.le (hS t ht').le)
      exact hA ⟨le_rfl,h1⟩ ⟨h1,le_rfl⟩ h1
    · have hx1 := le_of_not_ge h1
      have hS (t : ℝ) (ht : t∈Icc R 1) : 0<t := hR0.trans_le ht.1
      have hM : MonotoneOn f (Icc R 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (cont hS) (diff hS)
        intro t ht
        have ht' := interior_subset ht
        rw [(hd (hS t ht')).deriv]
        exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht'.2)
          (sub_nonpos.mpr ht'.1)) (mul_nonneg hR0.le (hS t ht').le)
      exact hM ⟨hR,hx1⟩ ⟨hR1,le_rfl⟩ hx1
  rw [hbase] at hval
  exact sub_nonpos.mp hval

/-- Signed derivative-product lower bound, retaining the loss from the
missing reciprocal second moment. This is the logarithmic exclusion in
the bridge220 signed-angle replay. -/
theorem medium_signed_derivative_log_lower {m : ℕ} (q : Fin m → ℂ) (hq : ∀j, ‖q j‖≤1)
    {a : ℝ} (ha : 0≤a) (ha1 : a<1) :
    let W := ∑ j,‖q j‖^2
    let R := ∑ j,(q j).re
    let J := ∑ j,(q j).im^2
    a^2*W-2*a*R-(4*a^2*(W-J)-4*a^3*(R-((m:ℝ)-W))+a^4*W)/(2*(1-a)^2) ≤
      2*Real.log ‖originProduct q a 1‖ := by
  let F (j : Fin m) := (1:ℂ)-(a:ℂ)*q j
  let h (j : Fin m) := a^2*‖q j‖^2-2*a*(q j).re
  let S (j : Fin m) := 4*a^2*(‖q j‖^2-(q j).im^2)-4*a^3*((q j).re-(1-‖q j‖^2))+a^4*‖q j‖^2
  have hden : 0 < 2*(1-a)^2 := mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr ha1))
  have hl (j) : 1-a ≤ ‖F j‖ := by
    have hh := norm_sub_norm_le (1:ℂ) ((a:ℂ)*q j)
    rw [norm_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg ha] at hh
    linarith only [hh,mul_le_of_le_one_right ha (hq j)]
  have hp (j) : 0<‖F j‖ := (sub_pos.mpr ha1).trans_le (hl j)
  have hs (j) : ‖F j‖^2=1+h j := by
    dsimp only [F,h]
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,
      Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im]; ring
  have hpoint (j) : h j-S j/(2*(1-a)^2) ≤ 2*Real.log ‖F j‖ := by
    have hk1 := pow_le_pow_left₀ (norm_nonneg (q j)) (hq j) 2
    have hk : ‖q j‖^2≤1 := by simpa using hk1
    have hre := (Complex.re_le_norm (q j)).trans (hq j)
    have hr := mul_nonneg (sub_nonneg.mpr hre) (sub_nonneg.mpr hk)
    have hh := mul_le_of_le_one_right (sq_nonneg ‖q j‖) hk
    have hnorm : ‖q j‖^2=(q j).re^2+(q j).im^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; ring
    have hc : (h j)^2≤S j := by
      dsimp only [h,S]
      nlinarith only [mul_le_mul_of_nonneg_left hh (pow_nonneg ha 4),
        mul_le_mul_of_nonneg_left (show (q j).re-1+‖q j‖^2 ≤ (q j).re*‖q j‖^2 by nlinarith only [hr])
          (by positivity : 0≤4*a^3),congrArg (fun t : ℝ => 4*a^2*t) hnorm]
    have hb := factor_log_lower (sq_pos_of_pos (sub_pos.mpr ha1))
      (show (1-a)^2≤1 by exact (pow_le_pow_left₀ (sub_nonneg.mpr ha1.le) (by linarith : 1-a≤1) 2).trans (by norm_num))
      (pow_le_pow_left₀ (sub_nonneg.mpr ha1.le) (hl j) 2)
    rw [Real.log_pow,hs j] at hb
    norm_num only [Nat.cast_ofNat] at hb
    rw [show 1+h j-1=h j by ring] at hb
    exact (sub_le_sub_left (div_le_div_of_nonneg_right hc hden.le) (h j)).trans hb
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun j _ => hpoint j
  have hsum : (∑ j, Real.log ‖F j‖) = Real.log ‖originProduct q a 1‖ := by
    simp only [originProduct,QuadraticTangZhang.originProduct,Complex.ofReal_one,mul_one,norm_prod,F]
    rw [Real.log_prod (fun j _ => (hp j).ne')]
  rw [←Finset.mul_sum,hsum,Finset.sum_sub_distrib,←Finset.sum_div] at hh
  dsimp only [h,S] at hh
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hh
  exact hh

/-- The Gaussian Cauchy bound for the median derivative, divided by the
exact critical-distance determinant at the marked root. -/
theorem EndpointViolation.median_derivative_product_cap {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ) = (rootPoly z).derivative.roots) :
    let D := ∏ j,‖(a:ℂ)-ζ j‖
    ‖originProduct (reciprocalFamily a ζ) a 1‖*(Real.sqrt ((m:ℝ)+1)*D) ≤ 33/20 := by
  let n := (m:ℝ)+1
  let D := ∏ j,‖(a:ℂ)-ζ j‖
  let B := ‖originProduct (reciprocalFamily a ζ) a 1‖
  have hn : 300 ≤ n := by dsimp [n]; exact_mod_cast (by omega : 300≤m+1)
  have hnp : 0<n := by linarith only [hn]
  have hrp : 0<Real.sqrt n := Real.sqrt_pos.mpr hnp
  have hrs := Real.sq_sqrt hnp.le
  let R := (Real.sqrt n)⁻¹
  have hR : 0<R := inv_pos.mpr hrp
  have hlow : 16 ≤ Real.sqrt n := by nlinarith only [hn,hrs,sq_nonneg (Real.sqrt n-16),Real.sqrt_nonneg n]
  have hrad : ‖(0:ℂ)‖+R≤6/25 := by rw [norm_zero,zero_add]; dsimp [R]; rw [inv_le_comm₀ hrp (by norm_num)]; linarith
  have hg := normalized_gaussian_derivative z v.total v.median 0 0 1 hR hrad
  simp only [zero_mul,one_mul,zero_add,norm_zero,map_zero,mul_zero,add_zero,norm_one,Nat.cast_add,Nat.cast_one,
    zero_pow (by decide : (2:ℕ)≠0)] at hg
  have hP : probePick 0 (1/R)=Real.sqrt n := by
    rw [show 1/R=Real.sqrt n by dsimp [R]; simp]
    unfold probePick; rw [if_neg (by linarith only [hrp])]; ring
  rw [hP] at hg
  have hnr : n*(R^2)=1 := by dsimp [R]; rw [inv_pow,hrs,mul_inv_cancel₀ hnp.ne']
  change ‖(rootPoly z).derivative.eval 0‖ ≤ Real.exp (n*R^2/2)*Real.sqrt n at hg
  rw [hnr] at hg
  have hBound : Real.exp (1/2:ℝ) ≤ 33/20 := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by norm_num)
    rw [←Real.exp_nat_mul]; norm_num
    linarith only [Real.exp_one_lt_d9]
  have hd := norm_derivative_eq_critical_product z (z i)
  rw [←hζ] at hd
  simp only [Multiset.map_coe,Multiset.prod_coe,List.map_ofFn,List.prod_ofFn,Function.comp_def,
    v.mark_eq,dist_eq_norm,Nat.cast_add,Nat.cast_one] at hd
  have he := v.derivative_product_at_shift ζ hζ a 1
  rw [mul_one,sub_self,Complex.ofReal_zero] at he
  rw [he,norm_mul,v.mark_eq,hd] at hg
  change B*(Real.sqrt n*D) ≤ 33/20
  apply (mul_le_mul_iff_right₀ hrp).mp
  nlinarith only [hg,mul_le_mul_of_nonneg_right hBound hrp.le,congrArg (fun t : ℝ => t*(D*B)) hrs]

end Borcea
