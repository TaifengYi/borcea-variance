import Borcea.EndpointMidPlanes

namespace Borcea.EndpointShape.MidPlanes
open BorceaVariance MeasureTheory

theorem degree_price {m : ℕ} (hm : 299≤m) {c E : ℝ} (cp : 0≤c) (c299 : 1≤299*c)
    (base : 299*Real.exp (-(299*c))≤E) : (m:ℝ)*Real.exp (-((m:ℝ)*c))≤E := by
  induction m, hm using Nat.le_induction with
  | base => simpa only [Nat.cast_ofNat] using base
  | succ m hm ih =>
    have mm : 299≤(m:ℝ) := by exact_mod_cast hm
    have en := (mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (Real.exp_nonneg _)).trans ih
    have cm : 1≤(m:ℝ)*c := c299.trans (mul_le_mul_of_nonneg_right mm cp)
    push_cast
    rw [show -(((m:ℝ)+1)*c)= -((m:ℝ)*c)+(-c) by ring,Real.exp_add,Real.exp_neg c,
      ←mul_assoc,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    have h := mul_le_mul_of_nonneg_right (show (m:ℝ)+1≤(1+c)*(m:ℝ) by nlinarith only [cm])
      (Real.exp_nonneg (-((m:ℝ)*c)))
    have x := mul_le_mul_of_nonneg_left (Real.add_one_le_exp c) en
    nlinarith only [h,x,ih,mul_le_mul_of_nonneg_left ih cp]

theorem base_price {d E : ℝ} (k : ℕ) (E0 : 0≤E) (h : (k:ℝ)≤299/d)
    (check : 299≤E*((27/10:ℝ)^k*(1+(299/d-k)+(299/d-k)^2/2))) :
    299*Real.exp (-(299*(1/d)))≤E := by
  rw [show (299:ℝ)*(1/d)=299/d by ring,Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  exact check.trans (mul_le_mul_of_nonneg_left (exp_lower_quadratic_after_nat _ h) E0)

theorem values {r s A B l h : ℚ} (c : Covered r s A B l h)
    {m : ℕ} (hm : 299≤m) {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a t : ℝ}
    (v : EndpointViolation z i a) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (al : (A:ℝ)≤a) (au : a≤B) (tl : (l:ℝ)≤t) (tu : t≤h) :
    let q := reciprocalFamily a ζ
    ‖originProduct q a t‖≤Real.exp (-((m:ℝ)*r)) ∧
    directMajorant q a t≤(∑j,‖q j‖^2)*Real.exp (-(((m:ℝ)-1)*r)+s) := by
  obtain ⟨G,B',l',h',b,β,g,ok,haB,hl0,hl,hh,hu,rate,slope⟩ := c a t al au tl tu
  have H := physical_plane (by omega : 0<m) g v ζ hζ ok haB hl0 hl hh hu
  refine ⟨H.1.trans (Real.exp_le_exp.mpr ?_),H.2.trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Finset.sum_nonneg fun _ _=>sq_nonneg _))⟩
  · nlinarith only [mul_le_mul_of_nonneg_left rate (Nat.cast_nonneg (α:=ℝ) m)]
  · have mm : 299≤(m:ℝ) := by exact_mod_cast hm
    nlinarith only [mul_le_mul_of_nonneg_left rate (show 0≤(m:ℝ)-1 by linarith only [mm]),slope]

theorem point_budget {r s A B l h : ℚ} (c : Covered r s A B l h)
    {m : ℕ} (hm : 299≤m) {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a t : ℝ}
    (v : EndpointViolation z i a) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (al : (A:ℝ)≤a) (au : a≤B) (tl : (l:ℝ)≤t) (tu : t≤h) {d E : ℝ}
    (rate : -(((m:ℝ)-1)*r)+s≤ -((m:ℝ)*(1/d)))
    (co : (m:ℝ)*Real.exp (-((m:ℝ)*(1/d)))≤E) :
    let q := reciprocalFamily a ζ
    directMajorant q a t≤secondMoment q*E := by
  intro q
  have H := (values c hm v ζ hζ al au tl tu).2
  change directMajorant q a t≤(∑j,‖q j‖^2)*_ at H
  rw [sum_sq_eq_card_mul_secondMoment (by omega : 0<m)] at H
  have H' := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr rate)
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (QuadraticTangZhang.secondMoment_nonneg q))
  nlinarith only [H,H',mul_le_mul_of_nonneg_left co (QuadraticTangZhang.secondMoment_nonneg q)]

end Borcea.EndpointShape.MidPlanes
