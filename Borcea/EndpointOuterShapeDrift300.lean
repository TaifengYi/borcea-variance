import Borcea.EndpointMiddleShapeQuarter300
import Borcea.EndpointCompactDeleted
import Borcea.CentroidFarClosure
import Borcea.EndpointBridgeLowDrift300

namespace Borcea
open BorceaVariance MeasureTheory

private theorem outer_exp_price {m : ℕ} (hm : 299≤m) :
    (m:ℝ)*Real.exp (-(m:ℝ)/32) ≤ 3/100 := by
  induction m, hm using Nat.le_induction with
  | base =>
    have e := exp_lower_quadratic_after_nat (x:=(299/32:ℝ)) 9 (by norm_num)
    norm_num at e ⊢
    rw [show -(299/32:ℝ)= -(299/32) by ring,Real.exp_neg,←div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _)]
    linarith only [e]
  | succ m hm ih =>
    have hmR : (299:ℝ)≤m := by exact_mod_cast hm
    push_cast
    rw [show -((m:ℝ)+1)/32= -(m:ℝ)/32+ -(1/32) by ring,Real.exp_add,Real.exp_neg,
      ←mul_assoc,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    have hz := Real.add_one_le_exp (1/32:ℝ)
    have h0 := mul_le_mul_of_nonneg_right
      (show (m:ℝ)+1 ≤ (1+1/32)*(m:ℝ) by linarith only [hmR]) (Real.exp_nonneg (-(m:ℝ)/32))
    nlinarith only [h0,ih,mul_le_mul_of_nonneg_left ih (show 0≤(1/32:ℝ) by norm_num),hz]

private theorem scale_part {m : ℕ} (q : Fin m → ℂ) (a b : ℝ) :
    (a*b)^2*(∫t in (0:ℝ)..1,t*directMajorant q (a*b) t)
      = a^2*(∫t in (0:ℝ)..b,t*directMajorant q a t) := by
  have sc := intervalIntegral.smul_integral_comp_mul_left (a:=(0:ℝ)) (b:=1)
    (fun t : ℝ => t*directMajorant q a t) b
  simp only [mul_zero,mul_one,smul_eq_mul] at sc
  have eq (t : ℝ) : b*t*directMajorant q a (b*t)=b*(t*directMajorant q (a*b) t) := by
    simp [directMajorant,Complex.ofReal_mul,mul_assoc]
  simp_rw [eq] at sc
  rw [intervalIntegral.integral_const_mul] at sc
  rw [←sc]; ring

/-- The supporting planes on the last three quarters and the quadratic
drift on the first quarter bound the real reciprocal mean throughout the
outer compact annulus from degree 300. -/
theorem EndpointViolation.outer_shape_drift_from300 {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : 9/4≤a) (hA : a≤6) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    (mean (reciprocalFamily a ζ)).re < (39/200)*a*secondMoment (reciprocalFamily a ζ) := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let f (t : ℝ) := a^2*(t*directMajorant q a t)
  have hm0 : 0<m := by omega
  have hmR : 299≤(m:ℝ) := by exact_mod_cast hm
  have hmP : 0<(m:ℝ) := by positivity
  have hp := v.radius_pos
  have hs : 0≤s := QuadraticTangZhang.secondMoment_nonneg q
  have hpos : 1≤a := by linarith only [ha]
  have hF := v.middle_strict_mass_floor_from300 hm hpos hA ζ hζ
  change 9/8<(1+a)^2*s at hF
  have sq := pow_le_pow_left₀ (by positivity : 0≤9*(1+a))
    (show 9*(1+a)≤13*a by linarith only [ha]) 2
  have sz : 537/1000≤a^2*s := by
    nlinarith only [hF,mul_le_mul_of_nonneg_right sq hs]
  have Y : (10:ℝ)≤(m:ℝ)*(a*(1/4))^2*s := by
    nlinarith only [mul_le_mul hmR sz (by norm_num) hmP.le]
  have far j : 1<‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
  have budget := v.segment_factor_budget hm0 ζ hζ hp.le le_rfl
  have hEnd : factorMean q a 1≤1 := by
    simpa only [factorMean,Complex.ofReal_one,mul_one,div_le_one hmP,q] using budget
  have hAs := FiniteExclusions.scaled_secondMoment_le_one_add_factor hm0 a hp.le ζ
    (fun j => (far j).le) hEnd
  change a*s≤1+1 at hAs
  have a2s : a^2*s≤12 := by nlinarith only [mul_le_mul_of_nonneg_left hAs hp.le,hA]
  have decay := outer_exp_price hm
  have dpos := Real.exp_pos (-(m:ℝ)/32)
  have de : Real.exp (-(m:ℝ)/32)≤1/100 := by
    nlinarith only [mul_le_mul_of_nonneg_right hmR dpos.le,decay]
  have decay2 : (m:ℝ)*Real.exp (-(m:ℝ)/16)≤3/10000 := by
    have H := mul_le_mul decay de dpos.le (by norm_num : (0:ℝ)≤3/100)
    rw [mul_assoc,←Real.exp_add] at H
    rw [show -(m:ℝ)/32 + -(m:ℝ)/32 = -(m:ℝ)/16 by ring] at H
    exact H.trans_eq (by norm_num)
  have W : ∑j,‖q j‖^2=(m:ℝ)*s := sum_sq_eq_card_mul_secondMoment hm0 _
  have cont : Continuous f := by dsimp only [f];unfold directMajorant;fun_prop
  have tail (t c E D : ℝ) (hc0 : 0≤c) (ht0 : 0≤t) (ht : t≤c)
      (dec : (m:ℝ)*Real.exp E≤D) (bound : directMajorant q a t≤(∑j,‖q j‖^2)*Real.exp E) :
      f t≤12*c*D := by
    rw [W] at bound
    have h1 := mul_le_mul_of_nonneg_left bound (mul_nonneg (sq_nonneg a) ht0)
    have h2 := mul_le_mul (mul_le_mul a2s ht ht0 (by norm_num : (0:ℝ)≤12)) dec
      (mul_nonneg hmP.le (Real.exp_nonneg E)) (mul_nonneg (by norm_num) hc0)
    dsimp only [f]
    nlinarith only [h1,h2]
  have mid t (ht : t∈Set.Icc (1/4:ℝ) (1/2)) : f t≤9/50 := by
    have H := EndpointShape.terminal_three_quarters_from300 hm v ζ hζ ha hA ht.1
      (by linarith only [ht.2])
    exact (tail t (1/2) _ _ (by norm_num) (by linarith only [ht.1]) ht.2 decay H.2).trans_eq (by norm_num)
  have late t (ht : t∈Set.Icc (1/2:ℝ) 1) : f t≤9/2500 := by
    have H := EndpointShape.terminal_half_from300 hm v ζ hζ ha hA ht.1 ht.2
    exact (tail t 1 _ _ (by norm_num) (by linarith only [ht.1]) ht.2 decay2 H.2).trans_eq (by norm_num)
  have midI := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (1/4:ℝ)≤1/2)
    (cont.intervalIntegrable _ _) (intervalIntegrable_const (c:=(9/50:ℝ))) mid
  have lateI := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (1/2:ℝ)≤1)
    (cont.intervalIntegrable _ _) (intervalIntegrable_const (c:=(9/2500:ℝ))) late
  rw [intervalIntegral.integral_const,smul_eq_mul] at midI lateI
  by_contra! high
  change 39/200*a*s≤(mean q).re at high
  have early := weighted_quadratic_integral_price hm0 q (a:=a*(1/4)) (by positivity)
    (T:=10) (P:=39/50) (by norm_num) (by norm_num) (by simpa using Y) (by push_cast;linarith only [high])
  rw [scale_part,←intervalIntegral.integral_const_mul] at early
  change (∫t in (0:ℝ)..1/4,f t)≤_ at early
  have check : (5/3)*EndpointProfile.integralPrice 10 (39/50-1/2) (39/50)<84/100 := by decide +kernel
  have r := Rat.cast_lt (K:=ℝ) |>.mpr check
  push_cast at r
  have H := v.middle_integral_floor_from300 hm hpos hA ζ hζ
  rw [←intervalIntegral.integral_const_mul] at H
  change 89/100≤∫t in (0:ℝ)..1,f t at H
  have split1 := intervalIntegral.integral_add_adjacent_intervals
    (cont.intervalIntegrable (μ:=volume) 0 (1/4)) (cont.intervalIntegrable _ (1/2))
  have split2 := intervalIntegral.integral_add_adjacent_intervals
    (cont.intervalIntegrable (μ:=volume) 0 (1/2)) (cont.intervalIntegrable _ 1)
  linarith only [early,r,midI,lateI,H,split1,split2]

end Borcea
