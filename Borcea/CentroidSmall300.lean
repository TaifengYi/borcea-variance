import Borcea.CentroidSmallScalar
import Borcea.CentroidSmallJoint

namespace Borcea
open BorceaVariance CentroidSmall FiniteExclusions

private lemma log_300_lower {u : ℝ} (hu : 300 ≤ u) : 57/10 ≤ Real.log u := by
  apply (Real.le_log_iff_exp_le (by linarith)).mpr
  apply (le_trans _ hu)
  apply le_of_pow_le_pow_left₀ (by decide : (10:ℕ)≠0) (by norm_num)
  rw [← Real.exp_nat_mul, show ((10:ℕ):ℝ)*(57/10)=(57:ℕ)*1 by norm_num,Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_d9.le 57).trans (by norm_num)

/-- The primitive test across a whole degree half-line, after imposing the
three radius and reciprocal-mass lower bounds represented by a register row. -/
private theorem exclude_row (j : Fin 48) {m : ℕ} (hm : 299≤m) {a g x : ℝ}
    (ha : 0≤a) (hb : a≤(hi j:ℝ)) (hgp : 0<g) (hg1 : g≤1) (hxeq : x=(m:ℝ)*g)
    (hL : (floorX j:ℝ) ≤ x) (hX : (m:ℝ)*a^2 ≤ (coef j:ℝ)*x)
    (htest : 1 ≤ (1-g)^m+((m:ℝ)/((m:ℝ)+1))*(3*a*(a+1/(m:ℝ)))+
      a^2*(1-(1+x)*(1-g)^m)/(((m:ℝ)+1)*g^2)) : False := by
  let E := (1-g)^m
  let C : ℝ := coef j
  let J : ℝ := joint j
  obtain ⟨_,_,hfloor,hC1,hC3,hstrict⟩ := row_facts j
  have hmR : (299:ℝ) ≤ m := by exact_mod_cast hm
  have hmp : 0 < (m:ℝ) := by linarith
  have hx : 1 ≤ x := hfloor.trans hL
  have hxp : 0 < x := by linarith
  have hE0 : 0 ≤ E := pow_nonneg (sub_nonneg.mpr hg1) _
  have hEpic : E ≤ Real.exp (-x) := by
    apply (pow_le_pow_left₀ (sub_nonneg.mpr hg1)
      (show 1-g ≤ Real.exp (-g) by linarith [Real.add_one_le_exp (-g)]) m).trans_eq
    rw [← Real.exp_nat_mul,mul_neg,hxeq]
  have hnon : 0 ≤ 1-(1+x)*E := by
    have h := mul_le_mul_of_nonneg_left hEpic (by linarith : 0 ≤ 1+x)
    rw [Real.exp_neg,← div_eq_mul_inv] at h
    have he : (1+x)/Real.exp x ≤ 1 := (div_le_one (Real.exp_pos _)).mpr
      (by linarith [Real.add_one_le_exp x])
    linarith
  have hj : (m:ℝ)/((m:ℝ)+1)*(3*a*(a+1/(m:ℝ))) ≤ J := by
    apply (mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr
      (by linarith))).trans
    dsimp only [J,joint]; push_cast
    exact mul_le_mul (by linarith) (add_le_add hb (div_le_div_of_nonneg_left zero_le_one
      (by norm_num) hmR)) (by positivity) (by linarith)
  have hfac : a^2/(((m:ℝ)+1)*g^2) ≤ C/x := by
    rw [div_le_div_iff₀ (by positivity) hxp]
    change (m:ℝ)*a^2 ≤ C*x at hX
    rw [hxeq] at hX ⊢
    nlinarith only [mul_le_mul_of_nonneg_right hX hgp.le,
      mul_nonneg (by linarith : 0≤C) (sq_nonneg g)]
  have ht : 1 ≤ J + C/x - (C/x+C-1)*E := by
    change 1 ≤ E+_+_ at htest
    have hh := mul_le_mul_of_nonneg_right hfac hnon
    have hcx : C/x*x=C := div_mul_cancel₀ _ hxp.ne'
    rw [show a^2/(((m:ℝ)+1)*g^2)*(1-(1+x)*E) =
      a^2*(1-(1+x)*E)/(((m:ℝ)+1)*g^2) by ring] at hh
    nlinarith only [htest,hj,hh,congrArg (·*E) hcx]
  have hnum : 0 ≤ C/x+C-1 := by
    have hC : 1≤ C := hC1
    linarith [div_nonneg (by linarith : 0≤C) hxp.le]
  have hB : (hi j:ℝ) ≤ 3/16 := by
    have h : hi j ≤ 3/16 := by
      dsimp [hi,RootLog.upper,idx]
      have hnum : (j.val:ℚ) ≤ 47 := by exact_mod_cast (show j.val≤47 by omega)
      linarith
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr h
  have hJ : J ≤ 1/8 := by
    change (joint j:ℝ) ≤ _
    dsimp [joint]; push_cast
    have hhi : 0≤(hi j:ℝ) := ha.trans hb
    nlinarith only [mul_le_mul hB (add_le_add_right hB (1/299:ℝ)) (by positivity)
      (by norm_num : (0:ℝ)≤3/16)]
  have hx3 : x < 4 := by
    by_contra! hh
    have hf : C/x ≤ 3/4 := (div_le_iff₀ hxp).mpr (by change C ≤ 3 at hC3; linarith)
    linarith only [ht,hJ,hf,mul_nonneg hnum hE0]
  have hlow : Real.exp (-(51/50)*x) ≤ E := by
    have hg : g ≤ 1/60 := by
      nlinarith only [hx3, hxeq, mul_le_mul_of_nonneg_right hmR hgp.le]
    have h₁ : 0 < 1-g := by linarith
    have he := Real.one_sub_inv_le_log_of_pos h₁
    have hh : -(51/50)*g ≤ 1-(1-g)⁻¹ := by
      rw [inv_eq_one_div]
      have hb' : 1/(1-g) ≤ 1+(51/50)*g := (div_le_iff₀ h₁).mpr (by
        nlinarith only [mul_le_mul_of_nonneg_right hg hgp.le,hgp.le])
      linarith
    have h := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hh.trans he) hmp.le)
    rw [Real.exp_nat_mul (Real.log (1-g)) m,Real.exp_log h₁] at h
    convert h using 1 <;> first | rfl | (rw [hxeq]; ring)
  have hscore : 1 ≤ score C x+J := by
    dsimp [score,CentroidSmall.rate]
    linarith only [ht,mul_le_mul_of_nonneg_left hlow hnum]
  have hmono := score_antitone hC1 hC3 hfloor hx hL
  linarith only [hscore,hmono,hstrict]

/-- No centered, unit-separated configuration of degree at least 300 can
have marked radius at most 3/16 and satisfy the physical gap estimate. -/
theorem centroid_small_exclusion_300 {m : ℕ} (hm : 299≤m)
    (z : Fin (m+1) → ℂ) (i : Fin (m+1)) {a : ℝ} (ha : 0≤a) (hb : a≤3/16)
    (hi : z i=(a:ℂ)) (c : ℂ) (hc : ∑ j,z j=0)
    (hcost : ∑ j, ‖z j-c‖^(33/20:ℝ) ≤ (m+1:ℕ))
    (hf : ∀ w, (rootPoly z).derivative.eval w=0 → 1 ≤ dist (z i) w)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hgap : a^2*secondMoment (reciprocalFamily a ζ) ≤
      (4*a+2)*(1-factorMean (reciprocalFamily a ζ) a 1)) : False := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let κ := factorMean q a 1
  let g := 1-κ
  let x := (m:ℝ)*g
  have hmR : (299:ℝ) ≤ m := by exact_mod_cast hm
  have hmp : 0 < (m:ℝ) := by linarith
  have hlog := log_300_lower (show 300≤(m:ℝ)+1 by linarith)
  have hd : (rootPoly z).derivative.eval (z i) ≠ 0 := by
    intro h; have he := hf _ h; rw [dist_self] at he; linarith
  have hfar (j : Fin m) : 1 ≤ ‖(a:ℂ)-ζ j‖ := by
    have hmem : ζ j ∈ (rootPoly z).derivative.roots := by rw [← hζ]; simp [List.mem_ofFn]
    simpa only [hi,dist_eq_norm] using hf _ (Polynomial.isRoot_of_mem_roots hmem)
  have hs0 : 0≤s := QuadraticTangZhang.secondMoment_nonneg q
  have hs : s≤1 := by
    have hh := sum_sq_eq_card_mul_secondMoment (by omega : 0<m) q
    have he := Finset.sum_le_sum (s:=Finset.univ) (fun j (_ : j∈Finset.univ) =>
      pow_le_pow_left₀ (norm_nonneg (q j)) ((norm_inv _).trans_le
        (inv_le_one_of_one_le₀ (hfar j))) 2)
    simp only [hh,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at he
    exact (mul_le_mul_iff_right₀ hmp).mp (by simpa only [mul_one] using he)
  have hk := factor_mean_le_reciprocal_power (by omega : 2≤m+1) z c hc hcost a ζ hζ hfar
  have ht := rpow_one_add_le_one_add_mul_self (s:=s-1) (by linarith)
    (by norm_num : (0:ℝ) ≤ 6/19) (by norm_num)
  rw [add_sub_cancel] at ht
  have hsg : 1-s ≤ (19/6)*g := by
    change κ ≤ s^(6/19:ℝ) at hk
    dsimp only [g]; linarith
  have hg0 : 0≤g := by linarith
  have hg1 : g≤1 := by dsimp only [g]; linarith [factorMean_nonneg q a 1]
  have hmark := small_mark_necessary (by omega : 2≤m+1) z i a ha (by linarith) hi c hc hcost hf
  push_cast at hmark
  have h2 : 47/20 ≤ (m:ℝ)*a^2 := by
    nlinarith only [hlog,hmark,mul_nonneg ha (show 0≤1-a by linarith)]
  obtain ⟨j,jlo,jhi⟩ := exists_row ha hb
  let A : ℝ := lo j
  let B : ℝ := CentroidSmall.hi j
  let C : ℝ := coef j
  let T : ℝ := cap j
  have hA : 0 ≤ A := by dsimp [A,lo,RootLog.lower]; positivity
  have hB : 0 ≤ B := ha.trans jhi
  obtain ⟨htp,ht1,_,hc1,_,_⟩ := row_facts j
  have hC : 0<C := by change (1:ℝ) ≤ C at hc1; linarith
  have hCeq : C=2+4*B+(19/6)*B^2 := by simp [C,B,coef]
  change a^2*s≤(4*a+2)*g at hgap
  have hX : (m:ℝ)*a^2 ≤ C*x := by
    dsimp only [x]; rw [hCeq]
    have hh : a^2 ≤ (2+4*B+(19/6)*B^2)*g := by
      have hsq := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha jhi 2) hg0
      nlinarith only [hgap,mul_le_mul_of_nonneg_left hsg (sq_nonneg a),hsq,
        mul_le_mul_of_nonneg_right jhi hg0]
    linarith only [mul_le_mul_of_nonneg_left hh hmp.le]
  have hgp : 0<g := by
    have hx : 0<x := pos_of_mul_pos_right (by linarith : 0<C*x) hC.le
    exact pos_of_mul_pos_right hx hmp.le
  have hl := physical_log_lower (by omega : 2≤m+1) z i a hi hd ζ hζ
  have hu := RootLog.physical_log_cap (by omega : 2≤m+1) z i a ha hi c hc hcost hd (idx j) jhi
  change Real.log ((m+1:ℕ):ℝ) ≤ _+((m:ℝ)/2)*(s-1) at hl
  change _ ≤ (m:ℝ)*T+3/4 at hu
  push_cast at hl
  have hms : 99/20 ≤ (m:ℝ)*T*s := by
    change T ≤ 1/2 at ht1
    nlinarith only [hl,hu,hlog,mul_nonneg (mul_nonneg hmp.le (sub_nonneg.mpr ht1))
      (sub_nonneg.mpr hs)]
  have hL : (floorX j:ℝ) ≤ x := by
    dsimp only [floorX]; push_cast
    apply max_le ((div_le_iff₀ hC).mpr (by linarith only [h2,hX]))
    apply max_le
    · rw [div_le_iff₀ hC]
      have he := mul_le_mul hmR (pow_le_pow_left₀ hA jlo 2) (sq_nonneg A) hmp.le
      linarith only [he,hX]
    · change (99/20)*A^2/(T*(2+4*B)) ≤ x
      have hpT : 0<T := htp
      rw [div_le_iff₀ (by positivity)]
      have hsmall := mul_le_mul hms (pow_le_pow_left₀ hA jlo 2) (sq_nonneg A) (by positivity)
      have hb₁ := mul_le_mul_of_nonneg_right jhi hg0
      have hh : a^2*s ≤ (2+4*B)*g := by linarith only [hgap,hb₁]
      dsimp only [x]
      nlinarith only [hsmall,mul_le_mul_of_nonneg_left hh (mul_nonneg hmp.le hpT.le)]
  have hfirst := centered_firstMoment_le (by omega : 0<m+1) z c hc hcost
  push_cast at hfirst
  have hJ := centroid_small_joint (by omega) z i ha hi hc hfirst ζ hζ hfar
  have htest := unit_primitive_joint (by omega) z i hi hd ζ hζ hfar hJ hgp (by
    change κ ≤ 1-(1-κ); linarith)
  exact exclude_row j hm ha jhi hgp hg1 rfl hL hX htest

end Borcea
