import Borcea.EndpointMiddleScaledMesh
import Borcea.EndpointMiddleScaledAlternative
import Borcea.EndpointTenthFockComplete
import Borcea.EndpointHundredthCompact300

namespace Borcea.ScaledDrift
open BorceaVariance MeasureTheory Set

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def energyBox1 : Box := ⟨(24/5),(241/50),(24/5),1⟩
private theorem energyPrice1 : sumPrice (panelDirect energyBox1)<88/100 := by decide +kernel
private def energyBox2 : Box := ⟨(241/50),(97/20),(241/50),1⟩
private theorem energyPrice2 : sumPrice (panelDirect energyBox2)<88/100 := by decide +kernel
private def energyBox3 : Box := ⟨(97/20),(99/20),(97/20),1⟩
private theorem energyPrice3 : sumPrice (panelDirect energyBox3)<88/100 := by decide +kernel
private def energyBox4 : Box := ⟨(99/20),(103/20),(99/20),1⟩
private theorem energyPrice4 : sumPrice (panelDirect energyBox4)<88/100 := by decide +kernel
private def energyBox5 : Box := ⟨(103/20),(53/10),(103/20),1⟩
private theorem energyPrice5 : sumPrice (panelDirect energyBox5)<88/100 := by decide +kernel

private theorem energy_cover {g X : ℝ} (gl : 24/5≤g) (gu : g≤53/10) (gx : g≤X) :
    ∃ b : Box, 0<(b.root:ℝ) ∧ (b.root:ℝ)≤X ∧ (5/2)/(b.root:ℝ)≤(b.lo:ℝ) ∧
      (b.lo:ℝ)≤g ∧ g≤(b.hi:ℝ) ∧ (b.hi:ℝ)≤53/10 ∧ b.imag=1 ∧ sumPrice (panelDirect b)<88/100 := by
  by_cases hi1 : g≤(241/50)
  · refine ⟨energyBox1,?_,?_,?_,?_,?_,?_,rfl,energyPrice1⟩ <;> norm_num [energyBox1] <;> linarith
  by_cases hi2 : g≤(97/20)
  · refine ⟨energyBox2,?_,?_,?_,?_,?_,?_,rfl,energyPrice2⟩ <;> norm_num [energyBox2] <;> linarith
  by_cases hi3 : g≤(99/20)
  · refine ⟨energyBox3,?_,?_,?_,?_,?_,?_,rfl,energyPrice3⟩ <;> norm_num [energyBox3] <;> linarith
  by_cases hi4 : g≤(103/20)
  · refine ⟨energyBox4,?_,?_,?_,?_,?_,?_,rfl,energyPrice4⟩ <;> norm_num [energyBox4] <;> linarith
  refine ⟨energyBox5,?_,?_,?_,?_,?_,?_,rfl,energyPrice5⟩ <;> norm_num [energyBox5] <;> linarith

theorem high_energy_excluded {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha6 : a≤6) (scale : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ)) :
    (∑ k, (reciprocalFamily a ζ k).re)/Real.sqrt (∑k, ‖reciprocalFamily a ζ k‖^2)<24/5 := by
  by_contra! high
  have ha := (v.tenth_radius_gt_from300 hm ζ hζ).le
  have hlo : 1/100≤(mean (reciprocalFamily a ζ)).re := by
    by_contra! bad
    exact (not_lt_of_ge ha6) (v.hundredth_radius_gt_six_from300 hm ζ hζ bad.le)
  let q := reciprocalFamily a ζ
  let W := ∑k, ‖q k‖^2
  let R := ∑k, (q k).re
  let J := ∑k, (q k).im^2
  let X := Real.sqrt W
  let g := R/X
  let j := J/W
  let c := min a (20/X)
  let D (u : ℝ) := directMajorant q u 1
  obtain ⟨stat,gL,gU,jo,hx,gx,jw⟩ := physical_stats hm (N:=299) (g₀:=0) (by norm_num) (by exact_mod_cast hm) (by norm_num) (by norm_num) v ζ hζ ha ha6 hlo scale
  change X^2=W at hx
  change g*X=R at gx
  change j*W=J at jw
  have hX := stat.xp
  have wp : 0<W := hx ▸ sq_pos_of_pos hX
  have hp := v.radius_pos
  have hm0 : 0<m := by omega
  have mp : 0<(m:ℝ) := by exact_mod_cast hm0
  have hq j : ‖q j‖≤1 := by
    have hj : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    change ‖((a:ℂ)-ζ j)⁻¹‖≤1
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (by simpa only [v.mark_eq,dist_eq_norm] using (v.outside _ (Polynomial.isRoot_of_mem_roots hj)).le)
  have six : 6*(g/X)≤a := by
    have ww : W=(m:ℝ)*secondMoment q := sum_sq_eq_card_mul_secondMoment hm0 q
    have rr : R=(m:ℝ)*(mean q).re := by change R=(m:ℝ)*(R/(m:ℝ));field_simp
    have ss : 6*R≤a*W := by rw [rr,ww]; nlinarith only [mul_le_mul_of_nonneg_left scale mp.le]
    rw [←mul_div_assoc,div_le_iff₀ hX]
    apply (mul_le_mul_iff_left₀ hX).mp
    nlinarith only [ss,congrArg (fun r:ℝ=>6*r) gx,congrArg (fun r:ℝ=>a*r) hx]
  change 24/5≤g at high
  have sixg : 6*g≤a*X := by
    rw [←mul_div_assoc,div_le_iff₀ hX] at six
    exact six
  have gle : g≤X := by linarith only [sixg,mul_le_mul_of_nonneg_right ha6 hX.le]
  obtain ⟨b,br,bx,hg,gl,gu,hG,ji,test⟩ := energy_cover high gU gle
  have ij : j≤(b.imag:ℝ) := by rw [ji,Rat.cast_one];exact jo
  have im : J≤(b.imag:ℝ)*W := jw.symm.trans_le (mul_le_mul_of_nonneg_right ij wp.le)
  have lo : 0<(b.lo:ℝ) := (by positivity : 0<(5/2)/(b.root:ℝ)).trans_le hg
  have hgu : R≤(b.hi:ℝ)*X := gx.symm.trans_le (mul_le_mul_of_nonneg_right gu hX.le)
  have energy : g^2≤m := by
    have mr : (299:ℝ)≤m := by exact_mod_cast hm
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

  have sh := mesh_bound D dc (panelDirect b) (fun k=>chord_nonneg ..) hp.le hX hx point
  change (∫u in (0:ℝ)..c,u*D u)≤(sumPrice (panelDirect b):ℝ) at sh
  have mass : 300≤a^2*((m:ℝ)*secondMoment q) := by
    have ww : W=(m:ℝ)*secondMoment q := sum_sq_eq_card_mul_secondMoment hm0 q
    rw [←ww,←hx,←mul_pow]
    have aX : 18≤a*X := by linarith only [sixg,high]
    have H := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤18) aX 2
    norm_num at H
    linarith only [H]
  have cost := v.middle_integral_floor_of_core_from300 hm ζ hζ (v.middle_core_of_mass hm ha6 ζ hζ mass)
  rw [compact_rescale_majorant] at cost
  change 9/10-1/100≤∫u in (0:ℝ)..a,u*D u at cost
  rw [←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 c) (hc.intervalIntegrable c a)] at cost
  have pt : (sumPrice (panelDirect b):ℝ)<88/100 := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_lt (K:=ℝ)).mpr test
  change (∫u in c..a,u*D u)≤1/100 at late
  linarith only [cost,sh,late,pt]
end Borcea.ScaledDrift

namespace Borcea
open BorceaVariance
/-- A moderate violation of degree at least 300 has normalized squared real drift below 23.04. -/
theorem EndpointViolation.middle_energy_lt_576_over_25 {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : a≤6) (hd : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ)) :
    (m:ℝ)*(mean (reciprocalFamily a ζ)).re^2 < (576/25)*secondMoment (reciprocalFamily a ζ) := by
  let q := reciprocalFamily a ζ
  let W := ∑j,‖q j‖^2
  let R := ∑j,(q j).re
  let X := Real.sqrt W
  have hm0 : 0<m := by omega
  have mp : 0<(m:ℝ) := by exact_mod_cast hm0
  have floor := (v.gaussian_reciprocal_moments hm0 ζ hζ).2.1
  change (m:ℝ)≤(1+a)^2*W at floor
  have wp : 0<W := by
    by_contra! bad
    linarith only [floor,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (1+a)) bad,mp]
  have xp : 0<X := Real.sqrt_pos.mpr wp
  have xx : X^2=W := Real.sq_sqrt wp.le
  have rr : R=(m:ℝ)*(mean q).re := by change R=(m:ℝ)*(R/(m:ℝ));field_simp
  have ww : W=(m:ℝ)*secondMoment q := sum_sq_eq_card_mul_secondMoment hm0 q
  have gl := ScaledDrift.high_energy_excluded hm v ζ hζ ha hd
  change R/X<24/5 at gl
  have nonneg := (v.gaussian_reciprocal_moments hm0 ζ hζ).2.2.1
  rw [Complex.re_sum] at nonneg
  change 0≤R at nonneg
  have sq := pow_lt_pow_left₀ ((div_lt_iff₀ xp).mp gl) nonneg (by decide : 2≠0)
  change (m:ℝ)*(mean q).re^2<576/25*secondMoment q
  apply (mul_lt_mul_iff_right₀ mp).mp
  nlinarith only [sq,xx,ww,congrArg (fun t:ℝ=>t^2) rr]
end Borcea

