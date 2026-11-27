import Borcea.EndpointCompactSharpRatio
import Borcea.EndpointBridgeMassFloor
import Borcea.EndpointBridgeLowDrift300

namespace Borcea
open BorceaVariance

theorem EndpointViolation.shifted_primitive_determinant {m : ℕ} (hm : 0 < m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots)
    {h M : ℝ} (hh : 0 ≤ h)
    (hM : (m:ℝ)*‖(rootPoly z).eval ((a-h:ℝ):ℂ)‖ ≤ ‖(rootPoly z).derivative.eval (z i)‖*M) :
    let q := reciprocalFamily a ζ
    1 ≤ ‖originProduct q h 1‖ + ‖mean q‖*M + h^2*(∫ t in (0:ℝ)..1, t*directMajorant q h t) := by
  let q := reciprocalFamily a ζ
  let I := ∫ t in (0:ℝ)..1, originProduct q h t
  have hid := marked_integral_identity z i ((a-h:ℝ):ℂ) v.simple
  have shift : ((a-h:ℝ):ℂ)-z i = -(h:ℂ) := by rw [v.mark_eq]; push_cast; ring
  rw [shift,←hζ] at hid
  have intEq (t : ℝ) : (((List.ofFn ζ : List ℂ) : Multiset ℂ).map
      (fun w => 1+(z i-w)⁻¹*(-(h:ℂ)*(t:ℂ)))).prod = originProduct q h t := by
    simp only [Multiset.map_coe,List.map_ofFn,Multiset.prod_coe,List.prod_ofFn,
      Function.comp_def,originProduct,QuadraticTangZhang.originProduct,q,reciprocalFamily,v.mark_eq]
    apply Finset.prod_congr rfl
    intro j _
    ring
  simp_rw [intEq] at hid
  have he := congrArg norm hid
  change ‖(-(h:ℂ)*(rootPoly z).derivative.eval (z i))*I‖ = _ at he
  simp only [norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg hh] at he
  have hcore : ‖(m:ℂ)*(h:ℂ)*mean q*I‖ ≤ ‖mean q‖*M := by
    have bound : (m:ℝ)*h*‖I‖ ≤ M := by
      apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr v.simple)).mp
      nlinarith only [hM,congrArg (fun x : ℝ => (m:ℝ)*x) he]
    simp only [norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_of_nonneg hh]
    nlinarith only [mul_le_mul_of_nonneg_left bound (norm_nonneg (mean q))]
  have hdif := differential_identity hm q h
  change originProduct q h 1+(m:ℂ)*(h:ℂ)*mean q*I+originRemainder q h=1 at hdif
  have tri := (norm_add_le (originProduct q h 1+(m:ℂ)*(h:ℂ)*mean q*I) (originRemainder q h)).trans
    (add_le_add_left (norm_add_le _ _) _)
  rw [hdif,norm_one] at tri
  exact tri.trans (add_le_add (add_le_add (le_refl _) hcore)
    (originRemainder_norm_le_direct_integral q h))


/-- A bounded shift costs exponentially little when the reciprocal second
moment is small enough to absorb the shifted ordinary-root product. -/
theorem EndpointViolation.small_second_moment_shift {m : ℕ} (hm : 1000≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {ε : ℝ} (he : 0≤ε) (he1 : ε≤1/10) (hs : secondMoment (reciprocalFamily a ζ)≤4/5) :
    (m:ℝ)*‖(rootPoly z).eval (ε:ℂ)‖ ≤ ‖(rootPoly z).derivative.eval (z i)‖*(1/100) := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let D := ‖(rootPoly z).derivative.eval (z i)‖
  have hn : 0<(m:ℝ)+1 := by positivity
  have hm0 : 0<m := by omega
  have hmR : (1000:ℝ)≤m := by exact_mod_cast hm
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
  have hroot : Real.sqrt s≤9/10 := (Real.sqrt_le_left (by norm_num)).mpr (by change s≤4/5 at hs; linarith only [hs])
  have hmean : (∑ j, ‖(ε:ℂ)-z j‖)/((m:ℝ)+1) ≤ 1+ε := by
    rw [div_le_iff₀ hn]
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => norm_sub_le (ε:ℂ) (z j))
    simp only [Complex.norm_real,Real.norm_of_nonneg he,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,v.total] at h
    linarith only [h]
  have hz : ‖(rootPoly z).eval (ε:ℂ)‖≤(1+ε)^(m+1) := by
    have h := prod_le_mean_pow Finset.univ (fun j => ‖(ε:ℂ)-z j‖) (by simp) (fun j _ => norm_nonneg _)
    simp only [Finset.card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_one] at h
    simpa only [rootPoly,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,norm_prod] using
      h.trans (pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) hn.le) hmean _)
  have hprod := mul_le_mul hrec hz (norm_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _)
  rw [pow_succ,←mul_assoc,←mul_pow] at hprod
  have hexp : 110≤Real.exp (10:ℝ) := le_trans (by norm_num) (exp_lower_quadratic_after_nat 10 (by norm_num))
  have hbase : Real.sqrt s*(1+ε) ≤ Real.exp (-(1/100:ℝ)) := by
    have h := mul_le_mul hroot (by linarith : 1+ε≤11/10) (by positivity) (by norm_num)
    linarith only [h,Real.add_one_le_exp (-(1/100:ℝ))]
  have hp := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (by positivity : 0≤1+ε)) hbase m
  rw [←Real.exp_nat_mul] at hp
  have hp' := hp.trans ((Real.exp_le_exp.mpr (by linarith only [hmR] : (m:ℝ)*(-(1/100)) ≤ -10)).trans
    (show Real.exp (-(10:ℝ))≤1/110 by rw [Real.exp_neg,←one_div]; exact one_div_le_one_div_of_le (by norm_num) hexp))
  have hb := hprod.trans (mul_le_mul hp' (by linarith : 1+ε≤11/10) (by positivity) (by norm_num))
  have hratio : (((m:ℝ)+1)*‖(rootPoly z).eval (ε:ℂ)‖)/D ≤ 1/100 := by
    rw [mul_div_right_comm]
    linarith only [hb]
  change _≤D*(1/100)
  nlinarith only [(div_le_iff₀ hD).mp hratio,norm_nonneg ((rootPoly z).eval (ε:ℂ))]

theorem EndpointViolation.compact_determinant_shift {m : ℕ} (hm : 1000≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/5≤a) (ha6 : a≤6) {d : ℝ} (hd : 0<d) (hdu : d≤1/4)
    (hds : d≤a*secondMoment (reciprocalFamily a ζ)/2)
    (hdr : d≤(mean (reciprocalFamily a ζ)).re)
    (hsmall : secondMoment (reciprocalFamily a ζ)≤4/5)
    (htest : let s := secondMoment (reciprocalFamily a ζ)
      let g := (1/10:ℝ)*(d/s)*d/(2*(a-d/s))
      0≤g → g≤1 → (1-g)^m+(2*a^2*s/d^2)*(1-g)^(m-1)+4/((m:ℝ)*d^2)<1/2) : False := by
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
  have hM := v.small_second_moment_shift hm ζ hζ he0 (by dsimp only [ε]; norm_num) hsmall
  rw [←show a-h=ε by dsimp only [h];ring] at hM
  have hhg := compact_moment_chord_general hm0 q hd hr hrd hrs.le he0 hrh (by linarith) (A:=a-r) le_rfl hdr hEnd
  have hk : 0≤1-g := (factorMean_nonneg q h 1).trans hhg.2
  have hg : 0≤g := by dsimp only [g]; exact div_nonneg (by positivity) (by linarith)
  have hdtest := v.shifted_primitive_determinant hm0 ζ hζ hh.le hM
  have hend := originProduct_endpoint_bound hm0 q h hhg.2
  have hmean := QuadraticTangZhang.norm_meanComplex_le_one hm0 q hs1
  have hcore : ‖mean q‖*(1/100)≤1/2 := by linarith only [hmean]
  have ht := hdtest.trans (add_le_add (add_le_add hend hcore) le_rfl)
  change 1≤(1-g)^m+1/2+h^2*(∫t in (0:ℝ)..1,t*directMajorant q h t) at ht
  have hi := compact_sloped_integral_general (by omega : 2≤m) q hq hp hh hha hd hr hs hrs rfl hrh (by linarith)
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
