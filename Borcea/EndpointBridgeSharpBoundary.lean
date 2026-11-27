import Borcea.EndpointBridgeHigh4000
import Borcea.EndpointOuterShapeDrift300
import Borcea.EndpointMiddleScaledCore
import Borcea.EndpointBridgeFockDeterminant

namespace Borcea
open BorceaVariance

theorem EndpointViolation.sharp_boundary_shift {m : ℕ} (hm : 2≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha6 : a≤9/4) {ε B : ℝ} (he0 : 0≤ε) (hea : ε≤a/2) (hB : 0≤B) {d : ℝ} (hd : 0<d) (hdu : d≤1/2)
    (hds : d≤a*secondMoment (reciprocalFamily a ζ)/2)
    (hdr : d≤(mean (reciprocalFamily a ζ)).re)
    (boundary : (m:ℝ)*‖(rootPoly z).eval (ε:ℂ)‖ ≤ ‖(rootPoly z).derivative.eval (z i)‖*B)
    (htest : let s := secondMoment (reciprocalFamily a ζ)
      let g := ε*(d/s)*d/(2*(a-d/s))
      0≤g → g≤1 → (1-g)^m+(2*a*(a-d/s)*s/d^2)*(1-g)^(m-1)+4/((m:ℝ)*d^2)<1-B) : False := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let r := d/s
  let h := a-ε
  let g := ε*r*d/(2*(a-r))
  have hp := v.radius_pos
  have hm0 : 0<m := by omega
  have hmp : 0<(m:ℝ) := by exact_mod_cast hm0
  have hsf : 1/(1+a)^2≤s := by
    have lo := v.floor
    rw [←hζ,v.mark_eq] at lo
    simpa [s,q,secondMoment,QuadraticTangZhang.secondMoment,reciprocalFamily,List.sum_ofFn,
      Function.comp_def,Complex.normSq_eq_norm_sq,dist_eq_norm,←inv_pow] using lo
  have hs : 0<s := lt_of_lt_of_le (by positivity) hsf
  have hfar j : 1<‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
  have hq j : ‖q j‖≤1 := by
    change ‖((a:ℂ)-ζ j)⁻¹‖≤1; rw [norm_inv]; exact inv_le_one_of_one_le₀ (hfar j).le
  have hs1 : s≤1 := (secondMoment_reciprocal_lt_one hm0 a ζ hfar).le
  have hr : 0<r := div_pos hd hs
  have hrs : r*s=d := div_mul_cancel₀ _ hs.ne'
  have hra : r≤a/2 := (div_le_iff₀ hs).mpr (by change d≤a*s/2 at hds; linarith only [hds])
  have hh : 0<h := by change 0<a-ε; linarith only [hea,hp]
  have hha : h≤a := sub_le_self _ he0
  have hrh : r≤h := by change r≤a-ε; linarith only [hra,hea]
  have hrd : r*d≤1 := by nlinarith only [mul_le_mul_of_nonneg_left hdu hr.le,hra,ha6]
  have hbd : h*d/2≤1 := by nlinarith only [mul_le_mul_of_nonneg_left hdu hh.le,hha,ha6]
  have hEnd : factorMean q a 1≤1 := by simpa only [factorMean,Complex.ofReal_one,mul_one,div_le_one hmp,q] using
    (show (∑j, ‖1-(a:ℂ)*q j‖)≤m from v.segment_factor_budget hm0 ζ hζ hp.le le_rfl)
  have hM : (m:ℝ)*‖(rootPoly z).eval ((a-h:ℝ):ℂ)‖ ≤ ‖(rootPoly z).derivative.eval (z i)‖*B := by
    rw [show a-h=ε by dsimp only [h];ring]
    exact boundary
  have hhg := compact_moment_chord_general hm0 q hd hr hrd hrs.le he0 hrh (by linarith) (A:=a-r) le_rfl hdr hEnd
  have hk : 0≤1-g := (factorMean_nonneg q h 1).trans hhg.2
  have hg : 0≤g := by dsimp only [g]; exact div_nonneg (by positivity) (by linarith)
  have hdtest := v.shifted_primitive_determinant hm0 ζ hζ hh.le hM
  have hend := originProduct_endpoint_bound hm0 q h hhg.2
  have hmean := QuadraticTangZhang.norm_meanComplex_le_one hm0 q hs1
  have hcore : ‖mean q‖*B≤B := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hmean hB
  have ht := hdtest.trans (add_le_add (add_le_add hend hcore) le_rfl)
  change 1≤(1-g)^m+B+h^2*(∫t in (0:ℝ)..1,t*directMajorant q h t) at ht
  have hi := compact_sloped_integral_general (by omega : 2≤m) q hq hp hh hha hd hr hs hrs rfl hrh (by linarith)
    hrd (A:=a-r) le_rfl (by linarith) hbd hdr hEnd
  dsimp only at hi
  rw [show a-h=ε by dsimp only [h]; ring] at hi
  have hbad := htest hg (by change g≤1; linarith only [hk])
  change (1-g)^m+(2*a*(a-d/s)*s/d^2)*(1-g)^(m-1)+4/((m:ℝ)*d^2)<1-B at hbad
  change h^2*(∫t in (0:ℝ)..1,t*directMajorant q h t)≤4/((m:ℝ)*d^2)+(2*a*(a-r)*s/d^2)*(1-g)^(m-1) at hi
  linarith only [hbad,ht,hi]

end Borcea

