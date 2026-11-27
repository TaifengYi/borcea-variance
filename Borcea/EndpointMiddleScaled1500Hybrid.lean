import Borcea.EndpointMiddleScaledAdjoint1500
import Borcea.EndpointMiddleScaled1500Prices
import Borcea.EndpointMiddleScaledVariable
import Borcea.EndpointHighMassTwentyComplete
import Borcea.EndpointOuterShapeAll
import Borcea.EndpointScaledEnergyTwentyThree
import Borcea.EndpointMiddleFloor1500
import Borcea.EndpointMiddleTailEight

namespace Borcea.ScaledDrift
open BorceaVariance MeasureTheory Set

def Covers1500 (N g₀ : ℚ) : Prop := ∀ a X g j : ℝ, Stats N a X g j → VariableFloor N a X g →
  1/5≤a → a≤9/4 → (g₀:ℝ)≤g → g≤24/5 → 0≤j → j≤1 →
    ∃ (b : Box) (l A : ℚ), 0<(b.root:ℝ) ∧ (b.root:ℝ)≤X ∧ (5/2)/(b.root:ℝ)≤(b.lo:ℝ) ∧
      (b.lo:ℝ)≤g ∧ g≤(b.hi:ℝ) ∧ (b.hi:ℝ)≤53/10 ∧ j≤(b.imag:ℝ) ∧
      0≤(l:ℝ) ∧ (l:ℝ)≤a ∧ a≤(A:ℝ) ∧ (DirectInterior b ∨ AdjInterior l A b)

theorem physical1500 {m : ℕ} (hm : 1500≤m) {N g₀ : ℚ} (n0 : 0<(N:ℝ)) (nM : (N:ℝ)≤m)
    (g0 : 0≤(g₀:ℝ)) (sg : 10000*(g₀:ℝ)^2≤N) (cov : Covers1500 N g₀)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (ha6 : a≤6) (hlo : 1/100≤(mean (reciprocalFamily a ζ)).re)
    (scale : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ)) : False := by
  let q := reciprocalFamily a ζ
  let W := ∑k, ‖q k‖^2
  let R := ∑k, (q k).re
  let J := ∑k, (q k).im^2
  let X := Real.sqrt W
  let g := R/X
  let j := J/W
  let c := min a (20/X)
  let D (u : ℝ) := directMajorant q u 1
  obtain ⟨stat,gL,gU,jo,hx,gx,jw⟩ := physical_stats (by omega : 299≤m) n0 nM g0 sg v ζ hζ ha ha6 hlo scale
  change X^2=W at hx
  change g*X=R at gx
  change j*W=J at jw
  have hX := stat.xp
  have wp : 0<W := hx ▸ sq_pos_of_pos hX
  have hp := v.radius_pos
  have hm0 : 0<m := by omega
  have mp : 0<(m:ℝ) := by exact_mod_cast hm0
  by_cases small : a≤1/5
  · exact v.moderate_twenty_from1501 hm ha small ζ hζ scale
  by_cases outer : 9/4≤a
  · exact v.outer_annulus_from600 (by omega) ζ hζ outer ha6
  have gu24 := (high_energy_excluded (by omega) v ζ hζ ha6 scale).le
  have varFloor : VariableFloor (N:ℝ) a X g := by
    intro k a1 k1 bound
    have H := v.variable_radius_floor hm0 ζ hζ a1 k1 bound
    change (m:ℝ)≤a*W+((k+1)*a-1)*R at H
    rw [hx,mul_assoc _ g X,gx]
    exact nM.trans H
  obtain ⟨b,l,A,br,bx,hg,gl,gu,hG,ij,l0,al,au,test⟩ := cov a X g j stat varFloor (le_of_not_ge small) (le_of_not_ge outer) gL gu24 stat.jp jo
  have hq j : ‖q j‖≤1 := by
    have hj : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    change ‖((a:ℂ)-ζ j)⁻¹‖≤1
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (by simpa only [v.mark_eq,dist_eq_norm] using (v.outside _ (Polynomial.isRoot_of_mem_roots hj)).le)
  have im : J≤(b.imag:ℝ)*W := jw.symm.trans_le (mul_le_mul_of_nonneg_right ij wp.le)
  have lo : 0<(b.lo:ℝ) := (by positivity : 0<(5/2)/(b.root:ℝ)).trans_le hg
  have hgu : R≤(b.hi:ℝ)*X := gx.symm.trans_le (mul_le_mul_of_nonneg_right gu hX.le)
  have six : 6*(g/X)≤a := by
    have ww : W=(m:ℝ)*secondMoment q := sum_sq_eq_card_mul_secondMoment hm0 q
    have rr : R=(m:ℝ)*(mean q).re := by change R=(m:ℝ)*(R/(m:ℝ));field_simp
    have ss : 6*R≤a*W := by rw [rr,ww]; nlinarith only [mul_le_mul_of_nonneg_left scale mp.le]
    rw [←mul_div_assoc,div_le_iff₀ hX]
    apply (mul_le_mul_iff_left₀ hX).mp
    nlinarith only [ss,congrArg (fun r:ℝ=>6*r) gx,congrArg (fun r:ℝ=>a*r) hx]
  have energy : g^2≤m := by
    have mr : (1500:ℝ)≤m := by exact_mod_cast hm
    nlinarith only [pow_le_pow_left₀ stat.gp gU 2,mr]
  have he : factorMean q a 1≤1 := by
    simpa only [factorMean,Complex.ofReal_one,mul_one,div_le_one mp] using v.segment_factor_budget hm0 ζ hζ hp.le le_rfl
  have dc : Continuous D := by dsimp only [D,directMajorant];fun_prop
  have dn u : 0≤D u := by dsimp only [D,directMajorant];positivity
  have point (k : ℕ) (u : ℝ) (hu : 0≤u) (hua : u≤a) (hlx : (node k:ℝ)≤u*X) (hux : u*X≤(node (k+1):ℝ)) :
      D u≤W*(panelDirect b k:ℝ) := by
    apply chord_sound hm0 q hq b rfl gx.symm im hx br bx hg gl gu (node k) (node (k+1))
      (by dsimp [node];push_cast;positivity) hlx hux hu (hua.trans ha6)
      (v.segment_factor_budget hm0 ζ hζ hu hua) hp six energy he
  have hc : Continuous (fun u:ℝ=>u*D u) := continuous_id.mul dc
  have late : (∫u in c..a,u*directMajorant q u 1)≤1/100 := by
    rcases le_total a (20/X) with e|e
    · rw [show c=a from min_eq_left e]; simp
    have ce : c=20/X := min_eq_right e
    have cX : c*X=20 := by rw [ce,div_mul_cancel₀ _ hX.ne']
    have bw : 3*R≤c*W := by
      change R≤(b.hi:ℝ)*X at hgu
      change X^2=W at hx
      nlinarith only [hgu,mul_le_mul_of_nonneg_right hG hX.le,congrArg (fun t:ℝ=>t*X) cX,congrArg (fun t:ℝ=>c*t) hx,hX.le]
    have cc : 400≤W*c^2 := by
      change X^2=W at hx
      nlinarith only [congrArg (fun t:ℝ=>t^2) cX,congrArg (fun t:ℝ=>c^2*t) hx]
    have T := v.middle_positive_tail_three hm0 ζ hζ ha6 (b:=c) (by rw [ce];positivity)
      (min_le_left _ _) bw (Or.inr cc)
    have E : (6300:ℝ)≤Real.exp (400/42) := by
      have H := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤27/10)
        (by linarith only [Real.exp_one_gt_d9] : 27/10≤Real.exp 1) 9
      rw [←Real.exp_nat_mul] at H
      norm_num at H
      exact (by linarith only [H] : (6300:ℝ)≤Real.exp 9).trans (Real.exp_le_exp.mpr (by norm_num))
    apply T.trans
    rw [show (-400/42:ℝ)=-(400/42) by ring,Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith only [E]

  have lateWeak : (∫u in c..a,u*directMajorant q u 1)≤(weakTail b:ℝ) := by
    unfold weakTail
    split_ifs with weak
    · push_cast
      rcases le_total a (20/X) with e|e
      · rw [show c=a from min_eq_left e];norm_num
      have ce : c=20/X := min_eq_right e
      have cX : c*X=20 := by rw [ce,div_mul_cancel₀ _ hX.ne']
      have h25 : (b.hi:ℝ)≤5/2 := by simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr weak
      have bw : 8*R≤c*W := by
        nlinarith only [hgu,mul_le_mul_of_nonneg_right h25 hX.le,
          congrArg (fun t:ℝ=>t*X) cX,congrArg (fun t:ℝ=>c*t) hx]
      have cc : 400≤W*c^2 := by nlinarith only [congrArg (fun t:ℝ=>t^2) cX,congrArg (fun t:ℝ=>c^2*t) hx]
      have T := v.middle_positive_tail_eight hm0 ζ hζ ha6 (b:=c) (by rw [ce];positivity)
        (min_le_left _ _) bw (Or.inr cc)
      apply T.trans
      norm_num
      rw [show (-20:ℝ)=-(20:ℝ) by ring,Real.exp_neg,←div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
      have E := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤27/10)
        (by linarith only [Real.exp_one_gt_d9] : 27/10≤Real.exp 1) 20
      rw [←Real.exp_nat_mul] at E
      norm_num at E
      linarith only [E]
    · simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using late
  rcases test with test|test
  · have sh := mesh_bound D dc (panelDirect b) (fun k=>chord_nonneg ..) hp.le hX hx point
    change (∫u in (0:ℝ)..c,u*D u)≤(sumPrice (panelDirect b):ℝ) at sh
    have band (d : ℝ) (cost : d≤∫u in (0:ℝ)..a,u*D u) (test : (sumPrice (panelDirect b):ℝ)+1/100<d) : False := by
      rw [←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 c) (hc.intervalIntegrable c a)] at cost
      change (∫u in c..a,u*D u)≤1/100 at late
      linarith only [cost,sh,late,test]
    unfold DirectInterior at test
    split_ifs at test with high
    · have gh : (29/10:ℝ)≤b.lo := by simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr high
      have sixg := (div_le_iff₀ hX).mp (show 6*g/X≤a by rw [mul_div_assoc];exact six)
      have ax : 87/5≤a*X := by linarith only [gh,gl,sixg]
      have mass : 300≤a^2*((m:ℝ)*secondMoment q) := by
        have ww : W=(m:ℝ)*secondMoment q := sum_sq_eq_card_mul_secondMoment hm0 q
        rw [←ww,←hx,←mul_pow]
        have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤87/5) ax 2
        nlinarith only [h]
      have cost := v.middle_integral_floor_of_core_from300 (by omega) ζ hζ (v.middle_core_of_mass (by omega) ha6 ζ hζ mass)
      rw [compact_rescale_majorant] at cost
      change 9/10-1/100≤∫u in (0:ℝ)..a,u*D u at cost
      apply band (89/100) (by linarith only [cost])
      simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using (Rat.cast_lt (K:=ℝ)).mpr test
    · apply band (71/100) (v.middle_fifteen_hundred_cost hm ζ hζ ha ha6 scale)
      simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using (Rat.cast_lt (K:=ℝ)).mpr test
  · obtain ⟨sect,cn,test⟩ := test
    have bc : b.imag < 1/2 := cn
    have cp (k : ℕ) : 0≤panelCubic b k := by
      unfold panelCubic
      apply mul_nonneg (div_nonneg (by unfold node;positivity) ((Rat.cast_pos (K:=ℝ)).mp br).le) (chord_nonneg ..)
    have C := mesh_bound (fun u=>u*D u) hc (panelCubic b) cp hp.le hX hx (by
      intro k u hu hua h₁ h₂
      have hb : u≤(node (k+1):ℝ)/b.root := (le_div_iff₀ br).mpr ((mul_le_mul_of_nonneg_left bx hu).trans h₂)
      have price := point k u hu hua h₁ h₂
      unfold panelCubic
      push_cast
      nlinarith only [mul_le_mul hb price (dn u) (div_nonneg (by unfold node;push_cast;positivity) br.le)])
    change (∫u in (0:ℝ)..c,u*(u*D u))≤(sumPrice (panelCubic b):ℝ) at C
    have cc0 : 0≤c := le_min hp.le (by positivity)
    have ca : c≤a := min_le_left _ _
    have hcc : Continuous (fun u=>u*(u*D u)) := continuous_id.mul hc
    have T : (∫u in c..a,u*(u*D u))≤(A:ℝ)*(weakTail b:ℝ) := by
      apply (intervalIntegral.integral_mono_on (μ:=volume) (f:=fun u=>u*(u*D u))
        (g:=fun u=>(A:ℝ)*(u*D u)) ca (hcc.intervalIntegrable _ _) ((continuous_const.mul hc).intervalIntegrable _ _) ?_).trans
      · rw [intervalIntegral.integral_const_mul]
        nlinarith only [mul_le_mul_of_nonneg_left lateWeak (hp.le.trans au)]
      · intro u hu
        exact mul_le_mul_of_nonneg_right (hu.2.trans au) (mul_nonneg (cc0.trans hu.1) (dn u))
    have full : (∫u in (0:ℝ)..a,u^2*directMajorant q u 1)≤(sumPrice (panelCubic b):ℝ)+A*(weakTail b:ℝ) := by
      simp_rw [pow_two,mul_assoc]
      rw [←intervalIntegral.integral_add_adjacent_intervals (hcc.intervalIntegrable 0 c) (hcc.intervalIntegrable c a)]
      exact add_le_add C T
    have lb : (b.lo:ℝ)*X≤(∑k,q k).re := by
      rw [Complex.re_sum]
      exact (mul_le_mul_of_nonneg_right gl hX.le).trans_eq gx
    have sec : (b.imag:ℝ)≤23/100 ∨ ((b.imag:ℝ)≤2/5 ∧ 5*(1+(A:ℝ))≤(l:ℝ)*(b.root:ℝ)) := by
      rcases sect with s|⟨s,e⟩
      · exact Or.inl (by simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr s)
      · exact Or.inr ⟨by simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr s,
          by simpa only [Rat.cast_mul,Rat.cast_add,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr e⟩
    have cN : (b.imag:ℝ)<1/2 := by simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using (Rat.cast_lt (K:=ℝ)).mpr bc
    apply adjoint_bound_interior hm v ζ hζ ha scale b l0 al au sec cN lo bx wp lb im full
    simpa only [Rat.cast_mul,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat,Rat.cast_min,Rat.cast_one,add_assoc] using (Rat.cast_lt (K:=ℝ)).mpr test
end Borcea.ScaledDrift
