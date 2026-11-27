import Borcea.EndpointModerateDeterminantGain
import Borcea.EndpointSharpDerivativeGain

namespace Borcea
open BorceaVariance

theorem EndpointViolation.sharp_end_determinant {m : ℕ} (hm : 6≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    let q := reciprocalFamily a ζ
    ‖originProduct q a 1‖*(Real.sqrt ((m:ℝ)+1)*(∏j,‖(a:ℂ)-ζ j‖))≤1 := by
  intro q
  let n := (m:ℝ)+1
  let D := ∏j,‖(a:ℂ)-ζ j‖
  let F := ‖originProduct q a 1‖
  have np : 0<n := by dsimp [n];positivity
  have xp := Real.sqrt_pos.mpr np
  have pp := median_energy_normalized (by omega : 7≤m+1) z v.total v.median
  simp only [Nat.cast_add,Nat.cast_one] at pp
  change _+_/n≤1 at pp
  have ed : ‖(rootPoly z).derivative.eval 0‖≤Real.sqrt n := by
    apply (Real.le_sqrt (norm_nonneg _) np.le).mpr
    apply (div_le_one np).mp
    linarith only [pp,sq_nonneg ‖(rootPoly z).eval 0‖]
  have h := norm_derivative_eq_critical_product z (z i)
  rw [←hζ] at h
  simp only [Multiset.map_coe,Multiset.prod_coe,List.map_ofFn,List.prod_ofFn,Function.comp_def,
    v.mark_eq,dist_eq_norm,Nat.cast_add,Nat.cast_one] at h
  have he := v.derivative_product_at_shift ζ hζ a 1
  rw [mul_one,sub_self,Complex.ofReal_zero] at he
  rw [he,norm_mul,v.mark_eq,h] at ed
  change n*D*F≤Real.sqrt n at ed
  change F*(Real.sqrt n*D)≤1
  apply (mul_le_mul_iff_left₀ xp).mp
  nlinarith only [ed,congrArg (fun x:ℝ=>F*D*x) (Real.sq_sqrt np.le)]

theorem EndpointViolation.moderate_end_gain {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {l w d E : ℝ} (hal : l≤a) (hw : 0≤w) (dp : 0<d) (ep : 0≤E)
    (gap : d≤299*(5*l/6-w)) (big : 1≤E*17*d) (small : 33/10≤E*17*Real.exp (300*w^2/8))
    (moderate : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ)) :
    ‖originProduct (reciprocalFamily a ζ) a 1‖ ≤ E := by
  let q := reciprocalFamily a ζ
  let D := ∏j,‖(a:ℂ)-ζ j‖
  let F := ‖originProduct q a 1‖
  let ω := (∑j,|‖z j‖-1|)/((m:ℝ)+1)
  let X := Real.sqrt ((m:ℝ)+1)
  have mr : (299:ℝ)≤m := by exact_mod_cast hm
  have hk : 17≤X := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith only [mr])
  have xp : 0<X := by linarith only [hk]
  have hm0 : 0<m := by omega
  have hf j : 1<‖(a:ℂ)-ζ j‖ := by
    have s : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots s)
  have hD : 1≤D := Finset.one_le_prod fun j _=>(hf j).le
  have Dp := zero_lt_one.trans_le hD
  have fp : 0≤F := norm_nonneg _
  change F≤E
  by_cases large : d≤D
  · have H := v.sharp_end_determinant (by omega) ζ hζ
    change F*(X*D)≤1 at H
    have k := mul_le_mul hk large dp.le xp.le
    apply (mul_le_mul_iff_left₀ (mul_pos (by norm_num : (0:ℝ)<17) dp)).mp
    nlinarith only [H,big,mul_le_mul_of_nonneg_left k fp]
  have rad := v.real_drift_radial_defect hm0 ζ hζ
  change (m:ℝ)*(a-(mean q).re-ω)≤D-D⁻¹ at rad
  have ss := (secondMoment_reciprocal_lt_one hm0 a ζ hf).le
  have md := moderate.trans (mul_le_of_le_one_right v.radius_pos.le ss)
  have pos : 0≤5*l/6-w := by linarith only [gap,dp]
  have lower : w≤ω := by
    by_contra! h
    have step : (m:ℝ)*(5*l/6-w)<(m:ℝ)*(a-(mean q).re-ω) :=
      mul_lt_mul_of_pos_left (by linarith only [hal,h,md]) (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right mr pos,gap,step,rad,inv_nonneg.mpr Dp.le,le_of_not_ge large]
  have H := v.median_derivative_radial_cap hm ζ hζ hw lower
  change F*(X*D)≤33/10*Real.exp (-((m:ℝ)+1)*w^2/8) at H
  have hi : -((m:ℝ)+1)*w^2/8≤-(300*w^2/8) := by
    nlinarith only [mul_le_mul_of_nonneg_right mr (sq_nonneg w)]
  have hh := H.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hi) (by norm_num))
  rw [Real.exp_neg,←div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)] at hh
  have xk : 17≤X*D := hk.trans (le_mul_of_one_le_right xp.le hD)
  apply (mul_le_mul_iff_left₀ (mul_pos (by norm_num : (0:ℝ)<17) (Real.exp_pos (300*w^2/8)))).mp
  nlinarith only [hh,small,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left xk fp) (Real.exp_pos (300*w^2/8)).le]

theorem EndpointViolation.moderate_end_gain_two_fifths {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) (ha : 2/5≤a)
    (moderate : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ)) :
    ‖originProduct (reciprocalFamily a ζ) a 1‖ ≤ 12/1000 := by
  apply v.moderate_end_gain hm ζ hζ (w:=31/100) (d:=5) ha (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) _ moderate
  have e := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤27/10) (by linarith only [Real.exp_one_gt_d9] : 27/10≤Real.exp 1) 3
  rw [←Real.exp_nat_mul] at e
  norm_num at e
  have ee := Real.exp_le_exp.mpr (by norm_num : (3:ℝ)≤300*(31/100)^2/8)
  linarith only [e,ee]

end Borcea
