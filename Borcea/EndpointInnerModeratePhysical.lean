import Borcea.EndpointInterior300Certificates
import Borcea.EndpointInterior300Weights
import Borcea.EndpointInterior300Kernel
import Borcea.EndpointInnerSchurStatistics
import Borcea.EndpointInnerGaussianEndWeight
import Borcea.EndpointInnerModeratePrices
import Borcea.EndpointInnerSevenTwentyFifthsBoundary
import Borcea.EndpointInnerThreeTenthsBoundary
import Borcea.EndpointScaledEnergyTwentyThree
import Borcea.EndpointMiddleTailEight
import Borcea.EndpointMiddleAdjointCells

namespace Borcea.ScaledDrift.InnerModerate
open BorceaVariance MeasureTheory Set Interior300

def Found (a X g j : ℝ) : Prop :=
  ∃ (b : Box) (j₀ l A Z : ℚ), 0<(b.root:ℝ) ∧ (b.root:ℝ)≤X ∧ 0<(b.lo:ℝ) ∧
    (b.lo:ℝ)≤g ∧ g≤(b.hi:ℝ) ∧ (b.hi:ℝ)≤53/10 ∧ 0≤(j₀:ℝ) ∧ (j₀:ℝ)≤j ∧ j≤(b.imag:ℝ) ∧
    0≤(l:ℝ) ∧ (l:ℝ)≤a ∧ a≤(A:ℝ) ∧ (Direct b l ∨ (b.imag<1/2 ∧ Mass b.lo b.imag Z ∧ Adjoint b j₀ l A Z))

def Covers : Prop := ∀ a X g j : ℝ, Stats 299 a X g j → VariableFloor 299 a X g → JointFloor a X g j →
  InnerSchurStats a X g j → 7/25≤a → a≤2/5 → 172/1000≤g → g≤24/5 → 0≤j → j≤1 → Found a X g j

theorem physical {m : ℕ} (hm : 299≤m) (cover : Covers)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 7/25≤a) (hA : a≤2/5) (hlo : 1/100≤(mean (reciprocalFamily a ζ)).re)
    (scale : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ)) : False := by
  let q := reciprocalFamily a ζ
  let W := ∑k,‖q k‖^2
  let R := ∑k,(q k).re
  let J := ∑k,(q k).im^2
  let M := ∑k,q k
  let Q := ∑k,q k^2
  let X := Real.sqrt W
  let g := R/X
  let j := J/W
  let c := min a (20/X)
  let D (u : ℝ) := directMajorant q u 1
  have ha6 : a≤6 := by linarith only [hA]
  obtain ⟨stat,gL,gU,jo,hx,gx,jw⟩ := physical_stats hm (N:=299) (g₀:=172/1000)
    (by norm_num) (by exact_mod_cast hm) (by norm_num) (by norm_num) v ζ hζ (by linarith only [ha]) ha6 hlo scale
  change X^2=W at hx
  change g*X=R at gx
  change j*W=J at jw
  have hX := stat.xp
  change 0<X at hX
  have wp : 0<W := hx ▸ sq_pos_of_pos hX
  have hp := v.radius_pos
  have hm0 : 0<m := by omega
  have mp : 0<(m:ℝ) := by exact_mod_cast hm0
  have high := (high_energy_excluded hm v ζ hζ ha6 scale).le
  have joint := joint_floor_stats hm v ζ hζ wp
  have varFloor : VariableFloor 299 a X g := by
    intro k a1 k1 bound
    have H := v.variable_radius_floor hm0 ζ hζ a1 k1 bound
    change (m:ℝ)≤a*W+((k+1)*a-1)*R at H
    rw [hx,mul_assoc _ g X,gx]
    exact (by exact_mod_cast hm : (299:ℝ)≤m).trans H
  obtain ⟨b,j₀,l,A,Z,br,bx,lo,gl,gu,hG,jp,j₀l,ij,lp,al,au,test⟩ :=
    cover a X g j stat varFloor joint (v.inner_schur_stats hm0 ζ hζ hA scale) ha hA (by simpa using gL) high stat.jp jo
  have hq k : ‖q k‖≤1 := by
    have hj : ζ k∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    change ‖((a:ℂ)-ζ k)⁻¹‖≤1
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (by simpa only [v.mark_eq,dist_eq_norm] using (v.outside _ (Polynomial.isRoot_of_mem_roots hj)).le)
  have im : J≤(b.imag:ℝ)*W := jw.symm.trans_le (mul_le_mul_of_nonneg_right ij wp.le)
  have hgu : R≤(b.hi:ℝ)*X := gx.symm.trans_le (mul_le_mul_of_nonneg_right gu hX.le)
  have hgl : (b.lo:ℝ)*X≤R := (mul_le_mul_of_nonneg_right gl hX.le).trans_eq gx
  have rr : M.re=R := Complex.re_sum _ _
  have ss : 6*R≤a*W := by
    have ww : W=(m:ℝ)*secondMoment q := sum_sq_eq_card_mul_secondMoment hm0 q
    have dr : R=(m:ℝ)*(mean q).re := by change R=(m:ℝ)*(R/(m:ℝ));field_simp
    change 6*(mean q).re≤a*secondMoment q at scale
    rw [dr,ww]
    nlinarith only [mul_le_mul_of_nonneg_left scale mp.le]
  obtain ⟨_,_,rp,ang,curv,qn,_⟩ := v.gaussian_reciprocal_moments hm0 ζ hζ
  change 0≤M.re at rp
  change a*J≤2*(1+a)*M.re at ang
  change Q.re=W-2*J at curv
  change ‖Q‖≤W at qn
  have qlow : (1-2*(b.imag:ℝ))*W≤Q.re := by linarith only [curv,im]
  have dc : Continuous D := by dsimp only [D,directMajorant];fun_prop
  have dn u : 0≤D u := by dsimp only [D,directMajorant];positivity
  have hc : Continuous (fun u:ℝ=>u*D u) := continuous_id.mul dc
  have point (k : ℕ) (u : ℝ) (hu : 0≤u) (hua : u≤a) (hlx : (node k:ℝ)≤u*X) (hux : u*X≤(node (k+1):ℝ)) :
      D u≤W*(kernelPrice b (node k) (node (k+1)):ℝ) := by
    apply kernel_price_sound hm0 q hq b hp hu hua rfl rfl hx br bx lo.le hgl
      (by simpa only [Q,Complex.re_sum] using qlow) ss (v.segment_factor_budget hm0 ζ hζ hp.le le_rfl)
      (v.segment_factor_budget hm0 ζ hζ hu hua) (node k) (node (k+1)) (by unfold node;push_cast;positivity) hlx hux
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
  have bounds : ‖originProduct q a 1‖≤(endpointCap l:ℝ) ∧
      1-((endpointCap l:ℝ)+578/1000/(determinant l:ℝ))≤∫u in (0:ℝ)..a,u*D u ∧
      (Real.sqrt W+‖M‖)*‖∫u in (0:ℝ)..a,originProduct q 1 u‖≤638/1000/(determinant l:ℝ) := by
    by_cases large : 3/10≤l
    · have l3 : (3/10:ℝ)≤l := by simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr large
      simpa only [endpointCap,determinant,if_pos large,Rat.cast_div,Rat.cast_ofNat]
        using v.inner_three_tenths_boundaries hm ζ hζ (l3.trans al) scale
    · simpa only [endpointCap,determinant,if_neg large,Rat.cast_div,Rat.cast_ofNat]
        using v.inner_seven_twenty_fifths_boundaries hm ζ hζ ha scale
  obtain ⟨endCap,directFloor,primitive⟩ := bounds
  rcases test with direct|⟨ju,sect,price⟩
  · have sh := mesh_bound D dc (dirPanel b) (fun k=>by apply div_nonneg <;> positivity) hp.le hX hx (by
      intro k u hu hua hl hh
      apply (point k u hu hua hl hh).trans (mul_le_mul_of_nonneg_left _ wp.le)
      exact (Rat.cast_le (K:=ℝ)).mpr (round_up _))
    change (∫u in (0:ℝ)..c,u*D u)≤(sumPrice (dirPanel b):ℝ) at sh
    change (∫u in c..a,u*D u)≤1/100 at late
    rw [←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 c) (hc.intervalIntegrable c a)] at directFloor
    unfold Direct at direct
    have price : (endpointCap l:ℝ)+578/1000/(determinant l:ℝ)+(sumPrice (dirPanel b):ℝ)+1/100<1 := by
      simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_lt (K:=ℝ)).mpr direct
    linarith only [sh,late,directFloor,price]
  · let V := X+‖M‖
    let K := markedGaussianAdjoint M Q
    let F (u : ℝ) := originProduct q 1 u
    let G (u : ℝ) := (u:ℂ)^2*adjointCubic q u*K u
    let JF (u : ℝ) := u*D u*(V*‖K u‖)
    have hV : 0≤V := add_nonneg hX.le (norm_nonneg _)
    have cp : 0<1-2*(b.imag:ℝ) := by
      have h : (b.imag:ℝ)<1/2 := by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_lt (K:=ℝ)).mpr ju
      linarith only [h]
    have realgl := hgl.trans_eq rr.symm
    have sector := sect M Q wp rp realgl qlow qn
    change (Z:ℝ)≤V*‖K 0‖ at sector
    have hK : Continuous K := continuous_iff_continuousAt.mpr fun t=>(markedGaussianAdjoint_deriv M Q t).continuousAt
    have hcj : Continuous JF := (continuous_id.mul dc).mul (continuous_const.mul hK.norm)
    have bound (k : ℕ) (u : ℝ) (hu : 0≤u) (hua : u≤a) (hlx : (node k:ℝ)≤u*X) (hux : u*X≤(node (k+1):ℝ)) :
        JF u≤W*(adjPanel b k:ℝ) := by
      have kp := point k u hu hua hlx hux
      have kw := gaussian_normalized_weights M Q wp hX hx lo cp realgl qlow qn
        (by unfold node;push_cast;positivity : 0≤(node k:ℝ)) hlx hux
      have kw' : V*‖K u‖≤(angularCell b (node k) (node (k+1)):ℝ) := by
        simpa only [angularCell,Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_mul,Rat.cast_min,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat,V,X,K] using kw
      have up : u≤(node (k+1):ℝ)/b.root := (le_div_iff₀ br).mpr ((mul_le_mul_of_nonneg_left bx hu).trans hux)
      have vK := mul_nonneg hV (norm_nonneg (K u))
      have wpK := (dn u).trans kp
      have hcK := mul_le_mul (mul_le_mul up kp (dn u) ((by positivity : 0≤u).trans up)) kw' vK
        (mul_nonneg (hu.trans up) wpK)
      apply hcK.trans
      unfold adjPanel
      apply le_trans _ (mul_le_mul_of_nonneg_left ((Rat.cast_le (K:=ℝ)).mpr (round_up _)) wp.le)
      push_cast;ring_nf <;> exact le_rfl
    have mesh := mesh_bound JF hcj (adjPanel b) (fun k=>by apply div_nonneg <;> positivity) hp.le hX hx bound
    change (∫u in (0:ℝ)..c,u*JF u)≤(sumPrice (adjPanel b):ℝ) at mesh
    have cc := le_min hp.le (by positivity : 0≤20/X)
    have ca : c≤a := min_le_left _ _
    have tailW (u : ℝ) (un : 0≤u) : V*‖K u‖≤(angularWeight b:ℝ) := by
      have h := gaussian_normalized_weights M Q wp hX hx lo cp realgl qlow qn (x:=0) (by norm_num) (mul_nonneg un hX.le) le_rfl
      simpa only [angularWeight,Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_min,
        mul_zero,add_zero,V,X,K] using h.trans (min_le_left _ _)
    have bw : 0≤(angularWeight b:ℝ) := (mul_nonneg hV (norm_nonneg (K a))).trans (tailW a hp.le)
    have tail : (∫u in c..a,u*JF u)≤(A:ℝ)*(weakTail b:ℝ)*(angularWeight b:ℝ) := by
      have cont := continuous_id.mul hcj
      have mono := intervalIntegral.integral_mono_on (μ:=volume) (f:=fun u=>u*JF u)
        (g:=fun u=>((A:ℝ)*(angularWeight b:ℝ))*(u*D u)) ca (cont.intervalIntegrable _ _)
        ((continuous_const.mul hc).intervalIntegrable _ _) (by
          intro u h
          have un := cc.trans h.1
          have m := mul_le_mul (h.2.trans au) (tailW u un) (mul_nonneg hV (norm_nonneg _)) (hp.le.trans au)
          dsimp only [JF]
          nlinarith only [mul_le_mul_of_nonneg_right m (mul_nonneg un (dn u))])
      rw [intervalIntegral.integral_const_mul] at mono
      change (∫u in c..a,u*D u)≤(weakTail b:ℝ) at lateWeak
      nlinarith only [mono,mul_le_mul_of_nonneg_left lateWeak (mul_nonneg (hp.le.trans au) bw)]
    have hG : Continuous G := by dsimp [G,adjointCubic];fun_prop
    have cubic : V*‖∫u in (0:ℝ)..a,G u‖ ≤ (sumPrice (adjPanel b):ℝ)+(A:ℝ)*(weakTail b:ℝ)*(angularWeight b:ℝ) := by
      apply (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm (μ:=volume) (f:=G) hp.le) hV).trans
      rw [←intervalIntegral.integral_const_mul]
      apply (intervalIntegral.integral_mono_on (μ:=volume) (f:=fun u=>V*‖G u‖) (g:=fun u=>u*JF u)
        hp.le ((continuous_const.mul hG.norm).intervalIntegrable _ _) ((continuous_id.mul hcj).intervalIntegrable _ _) ?_).trans
      · rw [←intervalIntegral.integral_add_adjacent_intervals (f:=fun u:ℝ=>u*JF u) ((continuous_id.mul hcj).intervalIntegrable 0 c)
          ((continuous_id.mul hcj).intervalIntegrable c a)]
        exact add_le_add mesh tail
      · intro u un
        have ab := adjointCubic_scaled_bound q hq (a:=1) (by norm_num) u
        simp only [Complex.ofReal_one,one_mul,one_pow] at ab
        have swap : directMajorant q 1 u=directMajorant q u 1 := by simp [directMajorant]
        rw [swap] at ab
        dsimp only [G,JF];rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg un.1]
        change ‖adjointCubic q u‖≤D u at ab
        nlinarith only [mul_le_mul_of_nonneg_right ab (mul_nonneg (sq_nonneg u) (mul_nonneg hV (norm_nonneg (K u))))]
    have ang0 : (j₀:ℝ)*a*W≤2*(1+a)*M.re := by
      nlinarith only [ang,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right j₀l wp.le) hp.le,
        congrArg (fun s:ℝ=>a*s) jw]
    have enW := end_weight_sound M Q b j₀ A wp hX hx lo cp realgl qlow qn hp.le au ang0
    change V*‖K a‖≤(endWeight b j₀ A:ℝ) at enW
    have extra := inner_gaussian_end_weight M Q wp hX hx hp lp al au lo cp br.le bx jp realgl qlow qn ang0
    have endW : V*‖K a‖≤(tailWeight b j₀ l A:ℝ) := by
      unfold tailWeight
      push_cast
      exact le_min enW extra
    have en : ‖F a‖≤(endpointCap l:ℝ) := by simpa [F,originProduct,QuadraticTangZhang.originProduct] using endCap
    have boundEnd := mul_le_mul en endW (mul_nonneg hV (norm_nonneg _)) ((norm_nonneg _).trans en)
    change V*‖∫u in (0:ℝ)..a,F u‖≤638/1000/(determinant l:ℝ) at primitive
    have ident := marked_adjoint_identity q a K (fun _=>0) continuous_const (fun t=>by
      simpa [M,Q] using markedGaussianAdjoint_deriv M Q t)
    simp only [mul_zero,intervalIntegral.integral_zero,sub_zero] at ident
    change K 0=F a*K a+(∫u in (0:ℝ)..a,F u)+(∫u in (0:ℝ)..a,G u) at ident
    have tri := (norm_add_le (F a*K a+∫u in (0:ℝ)..a,F u) (∫u in (0:ℝ)..a,G u)).trans
      (add_le_add_left (norm_add_le _ _) _)
    rw [←ident,norm_mul] at tri
    unfold Adjoint at price
    have price' : (endpointCap l:ℝ)*(tailWeight b j₀ l A:ℝ)+638/1000/(determinant l:ℝ)+(sumPrice (adjPanel b):ℝ)+
        (A:ℝ)*(weakTail b:ℝ)*(angularWeight b:ℝ)<(Z:ℝ) := by
      simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_lt (K:=ℝ)).mpr price
    nlinarith only [price',sector,mul_le_mul_of_nonneg_left tri hV,boundEnd,cubic,primitive]

end Borcea.ScaledDrift.InnerModerate
