import Borcea.Exterior

/-! Signed isolation of an exterior marked zero using the ordinary roots. -/

namespace Borcea

open Polynomial Metric
open scoped ComplexConjugate

/-- Inversion maps the unit circle about b onto the circle centered at
conj(b)/(|b|²−1) of radius 1/(|b|²−1). -/
private theorem circle_reciprocal_lower (b w z : ℂ) (hb : 1 < ‖b‖) (hw : ‖w‖ = 1) :
    (z * conj b).re - ‖z‖ ≤ (‖b‖ ^ 2 - 1) * (z / (b+w)).re := by
  have hbw : b+w ≠ 0 := by
    intro h
    have he : b = -w := eq_neg_of_add_eq_zero_left h
    rw [he,norm_neg,hw] at hb
    exact lt_irrefl _ hb
  let k : ℝ := ‖b‖^2-1
  have hn : (k:ℂ) = b*conj b-1 := by simp [k,Complex.mul_conj,Complex.sq_norm]
  have hid : (k:ℂ)/(b+w)-conj b = -(1+conj b*w)/(b+w) := by
    rw [hn]
    field_simp
    ring
  have hnum : ‖1+conj b*w‖ = ‖b+w‖ := by
    have hwc : conj w*w=1 := by rw [Complex.conj_mul',hw]; norm_num
    have he : 1+conj b*w = conj (b+w)*w := by
      rw [map_add,add_mul,hwc,add_comm]
    rw [he,norm_mul,Complex.norm_conj,hw,mul_one]
  have hu : ‖(k:ℂ)/(b+w)-conj b‖ = 1 := by
    rw [hid,norm_div,norm_neg,hnum,div_self (norm_ne_zero_iff.mpr hbw)]
  have he : z*((k:ℂ)/(b+w)-conj b) = (k:ℂ)*(z/(b+w))-z*conj b := by ring
  have bound := (abs_le.mp (Complex.abs_re_le_norm (z*((k:ℂ)/(b+w)-conj b)))).1
  rw [norm_mul,hu,mul_one,he,Complex.sub_re] at bound
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at bound
  rw [Complex.mul_re z (conj b)]
  dsimp only [k] at bound
  linarith only [bound]

/-- A function whose quotient by w has positive real part all around the
unit circle must vanish in the closed disk. -/
private theorem zero_of_positive_boundary (f : ℂ → ℂ)
    (hd : DifferentiableOn ℂ f (closedBall 0 1))
    (hb : ∀ w : ℂ, ‖w‖ = 1 → 0 < (f w / w).re) :
    ∃ w : ℂ, ‖w‖ ≤ 1 ∧ f w = 0 := by
  by_contra! hn
  have hne (w : ℂ) (hw : w ∈ closedBall (0:ℂ) 1) : f w ≠ 0 :=
    hn w (by simpa using mem_closedBall.mp hw)
  let g (w : ℂ) := Complex.exp (-(w/f w))
  have hg : DifferentiableOn ℂ g (closedBall 0 1) :=
    Complex.differentiable_exp.comp_differentiableOn ((differentiableOn_id.div hd hne).neg)
  obtain ⟨v,hv,hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm isBounded_ball
    ⟨0,mem_ball_self (by norm_num : (0:ℝ)<1)⟩ (hg.diffContOnCl_ball Set.Subset.rfl)
  rw [frontier_ball (0:ℂ) (by norm_num : (1:ℝ) ≠ 0)] at hv
  rw [closure_ball (0:ℂ) (by norm_num : (1:ℝ) ≠ 0)] at hmax
  have hv' : ‖v‖=1 := by simpa using mem_sphere.mp hv
  have hp := hb v hv'
  have hquot : 0 < (v / f v).re := by
    rw [← inv_div,Complex.inv_re]
    exact div_pos hp (Complex.normSq_pos.mpr (fun h => by rw [h] at hp; simp at hp))
  have hh := hmax (mem_closedBall_self (x:=(0:ℂ)) zero_le_one)
  change ‖g 0‖ ≤ ‖g v‖ at hh
  simp only [g,zero_div,neg_zero,Complex.exp_zero,norm_one,Complex.norm_exp,
    Complex.neg_re,Real.one_le_exp_iff] at hh
  linarith


/-- Signed isolation. Besides the ordinary unit disk about the mark, the
only possible companion region has the explicit nonpositive numerator below.
This works at every trial center of normalized mean radius one. -/
theorem signed_exterior_companion {n : ℕ} (hn : 3 ≤ n)
    (z : Fin n → ℂ) (i : Fin n) {a : ℝ} (ha : 1 < a) (hmark : z i = (a:ℂ))
    (htotal : ∑ j, ‖z j‖ = n)
    (hout : ∀ w, (rootPoly z).derivative.eval w = 0 → 1 < dist (z i) w) :
    ∃ j, j ≠ i ∧ (‖(a:ℂ)-z j‖ ≤ 1 ∨
      (z j ≠ 0 ∧ ‖z j‖*(‖(a:ℂ)-z j‖^2-2) + (z j*conj ((a:ℂ)-z j)).re ≤ 0)) := by
  classical
  let s := (Finset.univ : Finset (Fin n)).erase i
  let b := fun j => (a:ℂ)-z j
  have hac : ‖(a:ℂ)‖ = a := by simp [abs_of_pos (by linarith : 0 < a)]
  have hc : (s.card:ℂ) = (n:ℂ)-1 := by
    dsimp [s]; simp [Nat.cast_sub (by omega : 1 ≤ n)]
  have hsum : a + ∑ j ∈ s, ‖z j‖ = (n:ℝ) := by
    have h := (Finset.add_sum_erase Finset.univ (fun j => ‖z j‖) (Finset.mem_univ i)).trans htotal
    rwa [hmark,hac] at h
  by_contra! hnone
  have hfar (j : Fin n) (hj : j ∈ s) : 1 < ‖b j‖ := (hnone j (Finset.mem_erase.mp hj).1).1
  have hnon : ∃ j ∈ s, z j ≠ 0 := by
    by_contra! hall
    have hz : (∑ j ∈ s, ‖z j‖) = 0 := Finset.sum_eq_zero (fun j hj => by rw [hall j hj,norm_zero])
    have he : a = n := by simpa only [hz, add_zero] using hsum
    obtain ⟨w,hw,hd⟩ := critical_in_disk_of_isolated (by omega) z i 0 zero_lt_one
      (by simpa only [dist_zero_right,mul_one] using htotal) (fun j hj => by
        rw [hall j (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩),dist_zero_right,hmark,hac,he]
        exact_mod_cast (show 2*1<n by omega))
    exact (hout w hw).not_ge hd
  let G (w : ℂ) := (a:ℂ)+(n:ℂ)*w + w*∑ j ∈ s, z j/(b j+w)
  have hden (w : ℂ) (hw : ‖w‖ ≤ 1) (j : Fin n) (hj : j ∈ s) : b j+w ≠ 0 := by
    intro he
    have hh := hfar j hj
    rw [eq_neg_of_add_eq_zero_left he,norm_neg] at hh
    linarith
  have hsumdiff : DifferentiableOn ℂ (fun w : ℂ => ∑ j ∈ s, z j/(b j+w)) (closedBall 0 1) := by
    apply DifferentiableOn.fun_sum
    intro j hj
    apply (differentiableOn_const (z j)).div
    · fun_prop
    · intro w hw; exact hden w (by simpa using mem_closedBall.mp hw) j hj
  have hG : DifferentiableOn ℂ G (closedBall 0 1) := by dsimp only [G]; fun_prop
  obtain ⟨w,hw,hzero⟩ := zero_of_positive_boundary G hG (by
    intro w hw
    have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
    have he : G w/w = (a:ℂ)/w + (n:ℂ) + ∑ j ∈ s, z j/(b j+w) := by
      dsimp [G]; field_simp
    have hterm (j : Fin n) (hj : j ∈ s) (hz : z j ≠ 0) :
        -‖z j‖ < (z j/(b j+w)).re := by
      have h := circle_reciprocal_lower (b j) w (z j) (hfar j hj) hw
      have hp := (hnone j (Finset.mem_erase.mp hj).1).2 hz
      change 0 < ‖z j‖*(‖b j‖^2-2)+(z j*conj (b j)).re at hp
      have hd : 0 < ‖b j‖^2-1 := by nlinarith [hfar j hj,sq_nonneg (‖b j‖-1)]
      exact (mul_lt_mul_iff_right₀ hd).mp (by nlinarith only [h,hp])
    have hlt : (∑ j ∈ s, -‖z j‖) < ∑ j ∈ s, (z j/(b j+w)).re := by
      apply Finset.sum_lt_sum
      · intro j hj; by_cases hz : z j = 0
        · simp [hz]
        · exact (hterm j hj hz).le
      · obtain ⟨j,hj,hz⟩ := hnon
        exact ⟨j,hj,hterm j hj hz⟩
    have hlo := (abs_le.mp (Complex.abs_re_le_norm ((a:ℂ)/w))).1
    rw [norm_div,hac,hw,div_one] at hlo
    rw [he,Complex.add_re,Complex.add_re,Complex.re_sum,Complex.natCast_re]
    rw [Finset.sum_neg_distrib] at hlt
    linarith only [hsum,hlt,hlo])
  let x := (a:ℂ)+w
  let Q : Polynomial ℂ := ∏ j ∈ s, (X-C (z j))
  have hxd (j : Fin n) : x-z j = b j+w := by dsimp [x,b]; ring
  have hx : x-z i = w := by simp [x,hmark]
  have hp : rootPoly z = (X-C (z i))*Q :=
    (Finset.mul_prod_erase Finset.univ (fun j => X-C (z j)) (Finset.mem_univ i)).symm
  have hder := derivative_unmarked s z x (fun j hj => hxd j ▸ hden w hw j hj)
  have heval : Q.eval x = ∏ j ∈ s, (x-z j) := by simp [Q,eval_prod]
  change Q.derivative.eval x = _ at hder
  rw [← heval] at hder
  have hs : x*(∑ j ∈ s, (x-z j)⁻¹) = (n:ℂ)-1+∑ j ∈ s, z j/(b j+w) := by
    calc
      _ = ∑ j ∈ s, (1+z j/(b j+w)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [← hxd]
        field_simp [hxd j ▸ hden w hw j hj]
        ring
      _ = _ := by simp [Finset.sum_add_distrib,hc]
  have hpoly : x*(rootPoly z).derivative.eval x = G w*Q.eval x := by
    rw [hp,derivative_mul]
    simp only [derivative_X_sub_C,one_mul,eval_add,eval_mul,eval_sub,eval_X,eval_C,hx,hder]
    dsimp only [G]
    change ((a:ℂ)+w)*_ = _
    dsimp only [x] at hs
    linear_combination w*Q.eval x*hs
  have hx0 : x ≠ 0 := by
    intro h
    have he : (a:ℂ) = -w := eq_neg_of_add_eq_zero_left h
    have h' := congrArg norm he
    rw [hac,norm_neg] at h'
    linarith
  rw [hzero,zero_mul] at hpoly
  have hout' := hout x ((mul_eq_zero.mp hpoly).resolve_left hx0)
  rw [dist_comm,dist_eq_norm,hx] at hout'
  linarith

private theorem signed_companion_geometry {a : ℝ} (ha : 2 ≤ a) (z : ℂ) (hz : z ≠ 0)
    (h : ‖z‖*(‖(a:ℂ)-z‖^2-2)+(z*conj ((a:ℂ)-z)).re ≤ 0) :
    a-1 ≤ ‖z‖ ∧ ‖(a:ℂ)-z‖ ≤ 2 := by
  let r := ‖z‖
  let D := ‖(a:ℂ)-z‖
  have hr : 0 < r := norm_pos_iff.mpr hz
  have hD : 0 ≤ D := norm_nonneg _
  have hac : ‖(a:ℂ)‖ = a := by simp [abs_of_nonneg (by linarith : 0 ≤ a)]
  have dot : 2*(z*conj ((a:ℂ)-z)).re = a^2 - r^2 - D^2 := by
    dsimp only [r,D]
    rw [Complex.sq_norm,Complex.sq_norm]
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  change r*(D^2-2)+(z*conj ((a:ℂ)-z)).re ≤ 0 at h
  have hineq : (2*r-1)*D^2 + a^2 - r^2 - 4*r ≤ 0 := by linarith only [dot,h]
  have hlow : a-r ≤ D := by simpa only [hac,r,D] using norm_sub_norm_le (a:ℂ) z
  have hhigh : D ≤ a+r := by simpa only [hac,r,D] using norm_sub_le (a:ℂ) z
  constructor
  · by_contra! hbad
    by_cases hs : 1 ≤ 2*r
    · have hsquare := pow_le_pow_left₀ (by linarith : 0≤a-r) hlow 2
      have hpos := mul_pos hr (mul_pos (show 0<a-r-1 by linarith) (show 0<a-r+2 by linarith))
      nlinarith only [hineq,mul_le_mul_of_nonneg_left hsquare (sub_nonneg.mpr hs),hpos]
    · have hsquare := pow_le_pow_left₀ hD hhigh 2
      have hpos := mul_pos hr (mul_pos (show 0<a+r-2 by linarith) (show 0<a+r+1 by linarith))
      nlinarith only [hineq,mul_le_mul_of_nonpos_left hsquare (by linarith : 2*r-1≤0),hpos]
  · have hlo := (abs_le.mp (Complex.abs_re_le_norm (z*conj ((a:ℂ)-z)))).1
    rw [norm_mul, Complex.norm_conj] at hlo
    change -(r*D) ≤ _ at hlo
    by_contra! hbad
    have hp := mul_pos hr (mul_pos (by linarith : 0 < D-2) (by linarith : 0 < D+1))
    nlinarith only [hp,h,hlo]

/-- At radius at least two a violating mark has another occurrence of radius
at least a−1 within distance two. Both constraints apply to the same root. -/
theorem exterior_companion_radius_and_distance {n : ℕ} (hn : 3 ≤ n)
    (z : Fin n → ℂ) (i : Fin n) {a : ℝ} (ha : 2 ≤ a) (hmark : z i = (a:ℂ))
    (htotal : ∑ j, ‖z j‖ = n)
    (hout : ∀ w, (rootPoly z).derivative.eval w = 0 → 1 < dist (z i) w) :
    ∃ j, j ≠ i ∧ a-1 ≤ ‖z j‖ ∧ dist (z i) (z j) ≤ 2 := by
  obtain ⟨j,hj,he⟩ := signed_exterior_companion hn z i (by linarith) hmark htotal hout
  refine ⟨j,hj,?_⟩
  rw [hmark,dist_eq_norm]
  rcases he with h | ⟨hz,h⟩
  · have htri := norm_sub_norm_le (a:ℂ) (z j)
    rw [Complex.norm_real,Real.norm_of_nonneg (by linarith : 0 ≤ a)] at htri
    exact ⟨by linarith,by linarith⟩
  · exact signed_companion_geometry ha _ hz h

end Borcea