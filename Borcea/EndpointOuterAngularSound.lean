import Borcea.EndpointOuterShapeAngular
import Borcea.EndpointOuterAngularCover
import Borcea.EndpointOuterShapeCover
import Borcea.EndpointOuterShapeMoments

namespace Borcea.EndpointShape.Angular
open BorceaVariance MeasureTheory
open scoped ComplexConjugate

private theorem drift_mass {m : ℕ} (hm : 0<m) {z : Fin (m+1)→ℂ} {i : Fin (m+1)}
    {a : ℝ} (v : EndpointViolation z i a) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    let q := reciprocalFamily a ζ
    a*secondMoment q-1≤(mean q).re := by
  intro q
  have mp : 0<(m:ℝ) := by exact_mod_cast hm
  have far j : 1<‖(a:ℂ)-ζ j‖ := by
    have mem : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots mem)
  have qn j : ‖q j‖≤1 := (norm_inv _).trans_le (inv_le_one_of_one_le₀ (far j).le)
  have point (j : Fin m) : a*‖q j‖^2-(q j).re≤‖ζ j‖ := by
    have eq := reciprocal_product_identity a ζ (fun j=>norm_pos_iff.mp (zero_lt_one.trans (far j))) j
    change ζ j*q j=(a:ℂ)*q j-1 at eq
    have h := Complex.re_le_norm (ζ j*q j*conj (q j))
    rw [norm_mul,norm_mul,Complex.norm_conj,eq,sub_mul,mul_assoc,Complex.mul_conj,one_mul] at h
    simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      Complex.conj_re] at h
    rw [←Complex.sq_norm] at h
    nlinarith only [h,mul_le_of_le_one_right (norm_nonneg (ζ j))
      (show ‖q j‖^2≤1 by simpa using pow_le_pow_left₀ (norm_nonneg _) (qn j) 2)]
  have H := (Finset.sum_le_sum (s:=Finset.univ) fun j _=>point j).trans (v.middle_critical_sum_norm hm ζ hζ)
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,sum_sq_eq_card_mul_secondMoment hm] at H
  change a*secondMoment q-1 ≤ (∑j,(q j).re)/(m:ℝ)
  rw [le_div_iff₀ mp];linarith only [H]

/-- The scalar cover transfers to every normalized configuration in its
radius and degree interval. -/
theorem exclude_cover {m : ℕ} (hm : 299≤m) (hm1 : m≤10000)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 9/4≤a) (hA : a≤6) (hμ : 1/100≤(mean (reciprocalFamily a ζ)).re)
    {M E L U : ℚ} (cov : Covers M E ⟨L,U,0,2⟩) (hl : (L:ℝ)≤a) (hu : a≤U)
    (hmM : (M:ℝ)≤m) (hD : (m:ℝ)*Real.exp (-(m:ℝ)/32)≤(E:ℝ)) : False := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let μ := (mean q).re
  let k := a*s
  let S := Real.sqrt ((m:ℝ)*a)
  let ρ := a/S
  let W := ∑j,‖q j‖^2
  let X := ∑j,(q j).re
  let J := ∑j,(q j).im^2
  let R := ρ*X
  have hm0 : 0<m := by omega
  have mp : 0<(m:ℝ) := by exact_mod_cast hm0
  have ap := v.radius_pos
  have sp : 0<S := Real.sqrt_pos.mpr (mul_pos mp ap)
  have ss : S^2=(m:ℝ)*a := Real.sq_sqrt (by positivity)
  have rp : 0<ρ := div_pos ap sp
  have mrho : (m:ℝ)*ρ^2=a := by dsimp only [ρ];rw [div_pow,ss];field_simp
  have xm : X=(m:ℝ)*μ := by change X=(m:ℝ)*(X/(m:ℝ));field_simp
  have rr : ρ*R=a*μ := by dsimp only [R];rw [xm];linear_combination μ*mrho
  have μ0 : 0<μ := by change 1/100≤μ at hμ;linarith only [hμ]
  have xn : 0≤X := by rw [xm];positivity
  have rn : 0≤R := mul_nonneg rp.le xn
  have hs : 0≤s := QuadraticTangZhang.secondMoment_nonneg _
  have kn : 0≤k := mul_nonneg ap.le hs
  have wm : W=(m:ℝ)*s := sum_sq_eq_card_mul_secondMoment hm0 q
  have far j : 1<‖(a:ℂ)-ζ j‖ := by
    have mem : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots mem)
  have hEnd : factorMean q a 1≤1 := by
    simpa only [factorMean,Complex.ofReal_one,mul_one,div_le_one mp,q] using v.segment_factor_budget hm0 ζ hζ ap.le le_rfl
  have k2 := FiniteExclusions.scaled_secondMoment_le_one_add_factor hm0 a ap.le ζ (fun j=>(far j).le) hEnd
  change k≤1+1 at k2
  obtain ⟨b,ro,invS,inside,valid⟩ := cov a k ⟨hl,hu,by simpa using kn,by norm_num;linarith only [k2]⟩
  obtain ⟨al,au,kl,ku⟩ := inside
  obtain ⟨al2,kl0,ro0,inv0,sizeR,sizeI,low,middle,high⟩ := valid
  have alR : 2≤(b.al:ℝ) := by exact_mod_cast al2
  have alP : 0<(b.al:ℝ) := by linarith only [alR]
  have roP := Rat.cast_pos (K:=ℝ) |>.mpr ro0
  have ip := Rat.cast_pos (K:=ℝ) |>.mpr inv0
  have rq : ρ≤(ro:ℝ) := by
    have h := Rat.cast_le (K:=ℝ) |>.mpr sizeR
    push_cast at h
    have h2 : ρ^2≤(ro:ℝ)^2 := (mul_le_mul_iff_right₀ mp).mp (by
      nlinarith only [mrho,au,h,mul_le_mul_of_nonneg_right hmM (sq_nonneg (ro:ℝ))])
    exact (sq_le_sq₀ rp.le roP.le).mp h2
  have iq : 1/S≤(invS:ℝ) := by
    apply (div_le_iff₀ sp).mpr
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (mul_nonneg ip.le sp.le)
    have h := Rat.cast_le (K:=ℝ) |>.mpr sizeI
    push_cast at h
    nlinarith only [h,mul_le_mul_of_nonneg_right (mul_le_mul hmM al alP.le mp.le) (sq_nonneg (invS:ℝ)),
      congrArg (fun y:ℝ=>y*(invS:ℝ)^2) ss]
  have angP : 0<(angularPrice b:ℝ) := by dsimp [angularPrice];push_cast;positivity
  have ang := (v.gaussian_reciprocal_moments hm0 ζ hζ).2.2.2.1
  rw [Complex.re_sum] at ang
  change a*J≤2*(1+a)*X at ang
  have boundJ : J≤(angularPrice b:ℝ)*X := by
    have ac : 2/a≤2/(b.al:ℝ) := div_le_div_of_nonneg_left (by norm_num) alP al
    have J' : J≤(2+2/a)*X := by
      apply (mul_le_mul_iff_right₀ ap).mp
      calc
        _ ≤ 2*(1+a)*X := ang
        _ = _ := by field_simp;ring
    dsimp only [angularPrice];push_cast
    exact J'.trans (mul_le_mul_of_nonneg_right (add_le_add_right ac _) xn)
  have dbp : 0≤(driftBase b:ℝ) := by
    dsimp only [driftBase];push_cast
    apply le_trans _ (le_max_left _ _);positivity
  have base : (driftBase b:ℝ)≤a*μ := by
    dsimp only [driftBase];push_cast
    apply max_le
    · exact (by nlinarith only [mul_le_mul al hμ (by norm_num) ap.le])
    · apply mul_le_mul al _ (le_max_left _ _) ap.le
      exact max_le μ0.le (by linarith only [drift_mass hm0 v ζ hζ,kl])
  have fits (d : ℚ) (dn : 0≤(d:ℝ)) (dd : (d:ℝ)≤a*μ) :
      Fits (makeRow b ro invS d) k ρ (1/S) R X J := by
    refine ⟨by exact_mod_cast kl0,kl,ku,rq,iq,angP.le,boundJ,?_,?_⟩
    · change (0:ℝ)≤((d/ro:ℚ):ℝ);push_cast;positivity
    · change ((d/ro:ℚ):ℝ)≤R;push_cast
      rw [div_le_iff₀ roP]
      nlinarith only [dd,rr,mul_le_mul_of_nonneg_right rq rn]
  have capD : a^2*s≤(b.au:ℝ)*b.ku := by
    change a*s≤(b.ku:ℝ) at ku
    nlinarith only [mul_le_mul au ku (mul_nonneg ap.le hs) (ap.le.trans au)]
  have capA : a^3*s≤(b.au:ℝ)^2*b.ku := by
    nlinarith only [mul_le_mul au capD (mul_nonneg (sq_nonneg a) hs) (ap.le.trans au)]
  have tailD := late_budget hm v ζ hζ ha hA hD 1 capD
  have tailA := late_budget hm v ζ hζ ha hA hD 2 capA
  norm_num only [Nat.reduceAdd,pow_one] at tailD tailA
  have allI (p : ℕ) :
      a^(p+1)*(∫t in (0:ℝ)..1,t^p*directMajorant q a t)=
        a^(p+1)*(∫t in (0:ℝ)..1/4,t^p*directMajorant q a t)+a^(p+1)*(∫t in (1/4:ℝ)..1,t^p*directMajorant q a t) := by
    have cont : Continuous (fun t:ℝ=>t^p*directMajorant q a t) := by unfold directMajorant;fun_prop
    rw [←intervalIntegral.integral_add_adjacent_intervals (cont.intervalIntegrable (μ:=volume) 0 (1/4))
      (cont.intervalIntegrable _ 1),mul_add]
  have Dsplit := allI 1
  have Asplit := allI 2
  norm_num only [Nat.reduceAdd,pow_one] at Dsplit Asplit
  have direct (row : Row) (cf : Fits row k ρ (1/S) R X J)
      (cost : directCost b row E<998/1000) : False := by
    have early := (initial_moments hm hm1 v ζ hζ (by linarith only [ha]) hA row cf).1
    have floor := direct_outer_floor hm v ζ hζ ha
    have ck := Rat.cast_lt (K:=ℝ) |>.mpr cost
    dsimp only [directCost,midLate] at ck
    push_cast at early ck
    change 998/1000≤a^2*(∫t in (0:ℝ)..1,t*directMajorant q a t) at floor
    nlinarith only [floor,early,tailD,Dsplit,ck]
  by_cases tiny : J≤14/100*W
  · rcases low with h | h
    · exact direct _ (fits _ dbp base) h
    have cf := fits _ dbp base
    have early := (initial_moments hm hm1 v ζ hζ (by linarith only [ha]) hA _ cf).2
    have floor := adjoint_outer_tight_floor hm v ζ hζ ha hA hμ tiny
    have ck := Rat.cast_lt (K:=ℝ) |>.mpr h
    dsimp only [tightCost,midLate] at ck
    push_cast at early ck
    change 99/100≤387/100*a^3*(∫t in (0:ℝ)..1,t^2*directMajorant q a t) at floor
    nlinarith only [floor,early,tailA,Asplit,ck]
  have midBlock : (driftMid b:ℝ)≤a*μ := by
    dsimp only [driftMid];push_cast
    apply max_le base
    rw [div_le_iff₀ angP]
    have h : (14/100)*s≤(angularPrice b:ℝ)*μ := by
      apply (mul_le_mul_iff_right₀ mp).mp
      rw [wm] at tiny
      rw [xm] at boundJ
      linarith only [le_of_not_ge tiny,boundJ]
    change (b.kl:ℝ)≤a*s at kl
    nlinarith only [kl,mul_le_mul_of_nonneg_left h ap.le]
  have mid0 : 0≤(driftMid b:ℝ) := by
    dsimp only [driftMid];push_cast;exact dbp.trans (le_max_left _ _)
  by_cases small : J≤23/100*W
  · rcases middle with h | h
    · exact direct _ (fits _ mid0 midBlock) h
    have cf := fits _ mid0 midBlock
    have early := (initial_moments hm hm1 v ζ hζ (by linarith only [ha]) hA _ cf).2
    have floor := adjoint_outer_unit_floor hm v ζ hζ ha hA hμ small
    have ck := Rat.cast_lt (K:=ℝ) |>.mpr h
    dsimp only [adjointCost,midLate] at ck
    push_cast at early ck
    change 99/100≤23/5*a^3*(∫t in (0:ℝ)..1,t^2*directMajorant q a t) at floor
    nlinarith only [floor,early,tailA,Asplit,ck]
  have hiBlock : (driftHigh b:ℝ)≤a*μ := by
    dsimp only [driftHigh];push_cast
    apply max_le base
    rw [div_le_iff₀ angP]
    have h : (23/100)*s≤(angularPrice b:ℝ)*μ := by
      apply (mul_le_mul_iff_right₀ mp).mp
      rw [wm] at small
      rw [xm] at boundJ
      linarith only [le_of_not_ge small,boundJ]
    change (b.kl:ℝ)≤a*s at kl
    nlinarith only [kl,mul_le_mul_of_nonneg_left h ap.le]
  have hi0 : 0≤(driftHigh b:ℝ) := by
    dsimp only [driftHigh];push_cast;exact dbp.trans (le_max_left _ _)
  exact direct _ (fits _ hi0 hiBlock) high

end Borcea.EndpointShape.Angular
