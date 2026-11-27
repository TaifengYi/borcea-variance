import Borcea.EndpointMidModerateTail
import Borcea.EndpointMidPadeMoments
import Borcea.EndpointMidPrefixBudget

namespace Borcea.MidPade
open BorceaVariance OuterPade EndpointShape.MidPlanes MeasureTheory

private theorem unscale {p : ℕ} {S ρ a I W P C : ℝ} (sp : 0<S) (rp : 0<ρ)
    (rs : ρ*S=a) (wp : 0<W) (In : 0≤I) (budget : S^(p+1)*I/W≤P)
    (coefficient : ρ^(p+1)*W≤C) : a^(p+1)*I≤C*P := by
  have pn := (div_nonneg (mul_nonneg (pow_nonneg sp.le _) In) wp.le).trans budget
  have H := (div_le_iff₀ wp).mp budget
  calc
    _ = ρ^(p+1)*(S^(p+1)*I) := by rw [←rs,mul_pow];ring
    _ ≤ ρ^(p+1)*(P*W) := mul_le_mul_of_nonneg_left H (pow_nonneg rp.le _)
    _ = (ρ^(p+1)*W)*P := by ring
    _ ≤ C*P := mul_le_mul_of_nonneg_right coefficient pn

theorem moderate_budget {m : ℕ} (hm : 299≤m) (mhi : m≤10000) {z : Fin (m+1)→ℂ}
    {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 3/2≤a) (hA : a≤9/4)
    (low : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ))
    (b : Box) (v' : Constants) {S ρ k R : ℝ}
    (f : Scaled (reciprocalFamily a ζ) a b v' S ρ k R)
    (p : ℕ) (hp : p=1 ∨ p=2) {C A : ℝ}
    (coef : ρ^(p+1)*(∑j,‖reciprocalFamily a ζ j‖^2)≤C)
    (cap : a^(p+1)*secondMoment (reciprocalFamily a ζ)≤A) :
    let q := reciprocalFamily a ζ
    a^(p+1)*(∫t in (0:ℝ)..1,t^p*directMajorant q a t)≤
      C*((∑j∈Finset.range 130,area p j*step b v' j:ℚ):ℝ)+A*(if p=1 then 1/50 else 1/125) := by
  intro q
  let D (t : ℝ) := t^p*directMajorant q a t
  have ap := v.radius_pos
  have sn := QuadraticTangZhang.secondMoment_nonneg q
  have a0 : 0≤A := (mul_nonneg (pow_nonneg ap.le _) sn).trans cap
  have dn (t : ℝ) (hn : 0≤t) : 0≤D t := mul_nonneg (pow_nonneg hn _) (by unfold directMajorant;positivity)
  have dc : Continuous D := by dsimp only [D];unfold directMajorant;fun_prop
  have In : 0≤∫t in (0:ℝ)..1/4,D t := intervalIntegral.integral_nonneg (by norm_num) (fun t ht=>dn t ht.1)
  have early := mid_scaled_budget (by omega : 0<m) mhi v ζ hζ ha (by linarith only [hA]) b v' f p
    (fun _=>1) continuous_const (fun _=>1) (fun _=>by norm_num) (fun _ _ _ _ _ _ => by norm_num)
  simp only [mul_one] at early
  have H := unscale f.Sp f.ρp f.ρS f.wp In early coef
  have mid := prefix_budget hm v ζ hζ ha hA p cap
  have de : (m:ℝ)*Real.exp (-((m:ℝ)*(1/25)))≤1/400 := by
    apply degree_price hm (by norm_num) (by norm_num)
    exact base_price 11 (by norm_num) (by norm_num) (by norm_num)
  have tail := slice q p ap.le (by norm_num : (0:ℝ)≤9/10) (by norm_num : (9/10:ℝ)≤1)
    (by norm_num : (0:ℝ)≤1/100) cap (by
      intro t ht
      have tB := EndpointShape.mid_moderate_terminal hm v ζ hζ ha hA low ht.1 ht.2
      change directMajorant q a t≤(∑j,‖q j‖^2)*_ at tB
      rw [sum_sq_eq_card_mul_secondMoment (by omega : 0<m)] at tB
      rw [show -((m:ℝ)*(1/25))= -(m:ℝ)/25 by ring] at de
      nlinarith only [tB,mul_le_mul_of_nonneg_left de sn])
  have cost : prefixPrice p+(1/100)*size p (9/10) 1≤(if p=1 then 1/50 else 1/125) := by
    rcases hp with rfl|rfl <;> norm_num [prefixPrice,size]
  change a^(p+1)*(∫t in (0:ℝ)..1,D t)≤_
  rw [←intervalIntegral.integral_add_adjacent_intervals (dc.intervalIntegrable (μ:=volume) 0 (1/4))
      (dc.intervalIntegrable _ 1),←intervalIntegral.integral_add_adjacent_intervals
      (dc.intervalIntegrable (μ:=volume) (1/4) (9/10)) (dc.intervalIntegrable _ 1)]
  change a^(p+1)*(∫t in (1/4:ℝ)..9/10,D t)≤_ at mid
  change a^(p+1)*(∫t in (9/10:ℝ)..1,D t)≤_ at tail
  nlinarith only [H,mid,tail,mul_le_mul_of_nonneg_left cost a0]

end Borcea.MidPade
