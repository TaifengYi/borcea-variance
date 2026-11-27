import Borcea.EndpointCompactRatioHigh
import Borcea.EndpointMedianShift

namespace Borcea
open BorceaVariance

/-- The shifted physical test using the full interpolation distance a−r.
Its terminal exponent retains the radial dispersion at the geometric median. -/
theorem EndpointViolation.compact_sharp_shift {m : ℕ} (hm : 2≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha6 : a≤6) {d : ℝ} (hd : 0<d) (hdu : d≤1/4)
    (hds : d≤a*secondMoment (reciprocalFamily a ζ)/2)
    (hdr : d≤(mean (reciprocalFamily a ζ)).re)
    (hω : 32≤((m+1:ℕ):ℝ)*(a*secondMoment (reciprocalFamily a ζ)/4)^2)
    (hdev : a*secondMoment (reciprocalFamily a ζ)/4 ≤ (∑ j, |‖z j‖-1|)/((m:ℝ)+1))
    (htest : let s := secondMoment (reciprocalFamily a ζ)
      let g := (a*s/20)*(d/s)*d/(2*(a-d/s))
      0≤g → g≤1 → (1-g)^m+(2*a^2*s/d^2)*(1-g)^(m-1)+4/((m:ℝ)*d^2)<1/2) : False := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let r := d/s
  let ε := a*s/20
  let ω := a*s/4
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
  have hAs : a*s≤2 := by
    have he := v.segment_factor_budget hm0 ζ hζ hp.le le_rfl
    have hj (j : Fin m) : a*‖q j‖^2≤1+‖1-(a:ℂ)*q j‖ := by
      have htri := norm_sub_le (1:ℂ) (1-(a:ℂ)*q j)
      rw [sub_sub_cancel,norm_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le] at htri
      exact (mul_le_mul_of_nonneg_left (by nlinarith only [mul_le_mul_of_nonneg_left (hq j) (norm_nonneg (q j))] : ‖q j‖^2≤‖q j‖) hp.le).trans htri
    have ht := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hj j)
    simp only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,sum_sq_eq_card_mul_secondMoment hm0] at ht
    change ∑ j, ‖1-(a:ℂ)*q j‖≤(m:ℝ) at he
    apply (mul_le_mul_iff_right₀ hmp).mp
    dsimp only [s]; nlinarith only [ht,he]
  have he0 : 0≤ε := by dsimp only [ε]; positivity
  have he1 : ε≤1/10 := by dsimp only [ε]; linarith only [hAs]
  have hea : ε≤a/20 := by dsimp only [ε]; nlinarith only [mul_le_mul_of_nonneg_left hs1 hp.le]
  have hr : 0<r := div_pos hd hs
  have hrs : r*s=d := div_mul_cancel₀ _ hs.ne'
  have hra : r≤a/2 := (div_le_iff₀ hs).mpr (by change d≤a*s/2 at hds; linarith only [hds])
  have hh : 0<h := by dsimp only [h]; linarith
  have hha : h≤a := sub_le_self _ he0
  have hrh : r≤h := by dsimp only [h]; linarith
  have hrd : r*d≤1 := by nlinarith only [mul_le_mul_of_nonneg_left hdu hr.le,hra,ha6]
  have hbd : h*d/2≤1 := by nlinarith only [mul_le_mul_of_nonneg_left hdu hh.le,hha,ha6]
  have hEnd : factorMean q a 1≤1 := by simpa only [factorMean,Complex.ofReal_one,mul_one,div_le_one hmp,q] using
    (show (∑j, ‖1-(a:ℂ)*q j‖)≤m from v.segment_factor_budget hm0 ζ hζ hp.le le_rfl)
  have hω0 : 0≤ω := by dsimp only [ω]; positivity
  have hmshift := endpoint_median_shift_exp_strong (by omega : 0<m+1) z v.total v.median he0 he1 hω0
    (by simpa only [Nat.cast_add,Nat.cast_one] using hdev)
  have heq : 5*ε=ω := by dsimp only [ω,ε]; ring
  have harg : ((m+1:ℕ):ℝ)*(2*ε^2-ω^2/8)≤ -1 := by
    change 32≤((m+1:ℕ):ℝ)*ω^2 at hω
    rw [←heq] at hω ⊢
    nlinarith only [hω]
  have hrad := hmshift.trans ((Real.exp_le_exp.mpr harg).trans
    (show Real.exp (-(1:ℝ))≤1/2 by rw [Real.exp_neg,←one_div]; exact one_div_le_one_div_of_le (by norm_num) Real.exp_one_gt_two.le))
  have hM : ‖(rootPoly z).eval ((a-h:ℝ):ℂ)‖≤1/2 := by
    rw [show a-h=ε by dsimp only [h]; ring]
    simpa only [rootPoly,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,norm_prod] using hrad
  have hhg := compact_moment_chord_general hm0 q hd hr hrd hrs.le he0 hrh (by linarith) (A:=a-r) le_rfl hdr hEnd
  have hk : 0≤1-g := (factorMean_nonneg q h 1).trans hhg.2
  have hg : 0≤g := by dsimp only [g]; exact div_nonneg (by positivity) (by linarith)
  have ht := v.shifted_primitive_test hm0 ζ hζ hh.le hhg.2 hM
  change 1≤(1-g)^m+1/2+h^2*(∫t in (0:ℝ)..1,t*directMajorant q h t) at ht
  have hi := compact_sloped_integral_general hm q hq hp hh hha hd hr hs hrs rfl hrh (by linarith)
    hrd (A:=a-r) le_rfl (by linarith) hbd hdr hEnd
  dsimp only at hi
  rw [show a-h=ε by dsimp only [h]; ring] at hi
  have hA : 2*a*(a-r)*s/d^2 ≤ 2*a^2*s/d^2 := by
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    nlinarith only [mul_nonneg (mul_nonneg hp.le hr.le) hs.le]
  have hbad := htest hg (by change g≤1; linarith only [hk])
  change (1-g)^m+(2*a^2*s/d^2)*(1-g)^(m-1)+4/((m:ℝ)*d^2)<1/2 at hbad
  change h^2*(∫t in (0:ℝ)..1,t*directMajorant q h t)≤4/((m:ℝ)*d^2)+(2*a*(a-r)*s/d^2)*(1-g)^(m-1) at hi
  linarith only [hbad,ht,hi,mul_le_mul_of_nonneg_right hA (pow_nonneg hk (m-1))]

end Borcea
