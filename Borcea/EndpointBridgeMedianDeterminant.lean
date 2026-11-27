import Borcea.EndpointBridgeDeterminantShift

namespace Borcea
open BorceaVariance

/-- At a geometric median, the quadratic displacement cost permits reciprocal second moment up to 239/250. -/
theorem EndpointViolation.median_second_moment_shift {m : ℕ} (hm : 3000≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {ε : ℝ} (he : 0≤ε) (he1 : ε≤1/10) (hs : secondMoment (reciprocalFamily a ζ)≤239/250) :
    (m:ℝ)*‖(rootPoly z).eval (ε:ℂ)‖ ≤ ‖(rootPoly z).derivative.eval (z i)‖*(1/100) := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let D := ‖(rootPoly z).derivative.eval (z i)‖
  have hn : 0<(m:ℝ)+1 := by positivity
  have hm0 : 0<m := by omega
  have hmR : (3000:ℝ)≤m := by exact_mod_cast hm
  have hD : 0<D := norm_pos_iff.mpr v.simple
  have h := reciprocal_second_moment_lower (by omega : 2≤m+1) z (z i)
  rw [←hζ] at h
  have hpow : (((m:ℝ)+1)/D)^2≤s^m := by
    conv_rhs at h => rw [v.mark_eq]
    simpa [s,q,D,secondMoment,QuadraticTangZhang.secondMoment,reciprocalFamily,
      Complex.normSq_eq_norm_sq,List.map_ofFn,List.sum_ofFn,Function.comp_def,dist_eq_norm,inv_pow,div_pow] using h
  have hrec : ((m:ℝ)+1)/D ≤ (Real.sqrt s)^m := by
    apply (sq_le_sq₀ (div_nonneg hn.le hD.le) (pow_nonneg (Real.sqrt_nonneg _) _)).mp
    rw [← pow_mul,Nat.mul_comm m 2,pow_mul,Real.sq_sqrt (QuadraticTangZhang.secondMoment_nonneg q)]
    exact hpow
  have hroot : Real.sqrt s≤489/500 := (Real.sqrt_le_left (by norm_num)).mpr (by change s≤239/250 at hs; linarith only [hs])
  have hsmall : Real.sqrt s≤Real.exp (-(11/500:ℝ)) :=
    hroot.trans (by linarith only [Real.add_one_le_exp (-(11/500:ℝ))])
  have hpow' := pow_le_pow_left₀ (Real.sqrt_nonneg s) hsmall m
  rw [←Real.exp_nat_mul] at hpow'
  have hshift := endpoint_median_shift_exp_strong (by omega : 0<m+1) z v.total v.median he he1
    (ω:=0) le_rfl (div_nonneg (Finset.sum_nonneg fun _ _=>abs_nonneg _) (Nat.cast_nonneg _))
  have hz : ‖(rootPoly z).eval (ε:ℂ)‖ ≤ Real.exp (((m:ℝ)+1)*(2*ε^2)) := by
    simpa only [rootPoly,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,norm_prod,
      Nat.cast_add,Nat.cast_one,zero_pow (by decide : 2≠0),zero_div,sub_zero] using hshift
  have hprod := mul_le_mul (hrec.trans hpow') hz (norm_nonneg _) (Real.exp_pos _).le
  rw [←Real.exp_add] at hprod
  have harg : (m:ℝ)*(-(11/500))+((m:ℝ)+1)*(2*ε^2)≤ -5 := by
    have hε := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he he1 2) hn.le
    nlinarith only [hε,hmR]
  have hratio := hprod.trans ((Real.exp_le_exp.mpr harg).trans
    (show Real.exp (-(5:ℝ))≤1/100 by
      rw [Real.exp_neg,←one_div]
      exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) (exp_lower_quadratic_after_nat 5 (by norm_num : (5:ℝ)≤5)))))
  change _≤D*(1/100)
  rw [div_mul_eq_mul_div] at hratio
  nlinarith only [(div_le_iff₀ hD).mp hratio,norm_nonneg ((rootPoly z).eval (ε:ℂ))]

theorem EndpointViolation.compact_median_determinant_shift {m : ℕ} (hm : 3000≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/5≤a) (ha6 : a≤6) {d : ℝ} (hd : 0<d) (hdu : d≤1/4)
    (hds : d≤a*secondMoment (reciprocalFamily a ζ)/2)
    (hdr : d≤(mean (reciprocalFamily a ζ)).re)
    (hsmall : secondMoment (reciprocalFamily a ζ)≤239/250)
    (htest : let s := secondMoment (reciprocalFamily a ζ)
      let g := (1/10:ℝ)*(d/s)*d/(2*(a-d/s))
      0≤g → g≤1 → (1-g)^m+(2*a^2*s/d^2)*(1-g)^(m-1)+4/((m:ℝ)*d^2)<99/100) : False := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let r := d/s
  let ε := (1/10:ℝ)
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
  have he0 : 0≤ε := by norm_num [ε]
  have hea : ε≤a/2 := by dsimp only [ε]; linarith only [ha]
  have hr : 0<r := div_pos hd hs
  have hrs : r*s=d := div_mul_cancel₀ _ hs.ne'
  have hra : r≤a/2 := (div_le_iff₀ hs).mpr (by change d≤a*s/2 at hds; linarith only [hds])
  have hh : 0<h := by change 0<a-1/10; linarith only [ha]
  have hha : h≤a := sub_le_self _ he0
  have hrh : r≤h := by change r≤a-1/10; linarith only [hra,ha]
  have hrd : r*d≤1 := by nlinarith only [mul_le_mul_of_nonneg_left hdu hr.le,hra,ha6]
  have hbd : h*d/2≤1 := by nlinarith only [mul_le_mul_of_nonneg_left hdu hh.le,hha,ha6]
  have hEnd : factorMean q a 1≤1 := by simpa only [factorMean,Complex.ofReal_one,mul_one,div_le_one hmp,q] using
    (show (∑j, ‖1-(a:ℂ)*q j‖)≤m from v.segment_factor_budget hm0 ζ hζ hp.le le_rfl)
  have hM := v.median_second_moment_shift hm ζ hζ he0 (by dsimp only [ε]; norm_num) hsmall
  rw [←show a-h=ε by dsimp only [h];ring] at hM
  have hhg := compact_moment_chord_general hm0 q hd hr hrd hrs.le he0 hrh (by linarith) (A:=a-r) le_rfl hdr hEnd
  have hk : 0≤1-g := (factorMean_nonneg q h 1).trans hhg.2
  have hg : 0≤g := by dsimp only [g]; exact div_nonneg (by positivity) (by linarith)
  have hdtest := v.shifted_primitive_determinant hm0 ζ hζ hh.le hM
  have hend := originProduct_endpoint_bound hm0 q h hhg.2
  have hmean := QuadraticTangZhang.norm_meanComplex_le_one hm0 q hs1
  have hcore : ‖mean q‖*(1/100)≤1/100 := by linarith only [hmean]
  have ht := hdtest.trans (add_le_add (add_le_add hend hcore) le_rfl)
  change 1≤(1-g)^m+1/100+h^2*(∫t in (0:ℝ)..1,t*directMajorant q h t) at ht
  have hi := compact_sloped_integral_general (by omega : 2≤m) q hq hp hh hha hd hr hs hrs rfl hrh (by linarith)
    hrd (A:=a-r) le_rfl (by linarith) hbd hdr hEnd
  dsimp only at hi
  rw [show a-h=ε by dsimp only [h]; ring] at hi
  have hA : 2*a*(a-r)*s/d^2 ≤ 2*a^2*s/d^2 := by
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    nlinarith only [mul_nonneg (mul_nonneg hp.le hr.le) hs.le]
  have hbad := htest hg (by change g≤1; linarith only [hk])
  change (1-g)^m+(2*a^2*s/d^2)*(1-g)^(m-1)+4/((m:ℝ)*d^2)<99/100 at hbad
  change h^2*(∫t in (0:ℝ)..1,t*directMajorant q h t)≤4/((m:ℝ)*d^2)+(2*a*(a-r)*s/d^2)*(1-g)^(m-1) at hi
  linarith only [hbad,ht,hi,mul_le_mul_of_nonneg_right hA (pow_nonneg hk (m-1))]

end Borcea
