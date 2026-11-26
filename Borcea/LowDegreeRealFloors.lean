import Borcea.LowDegreeCoefficientBounds

namespace Borcea.LowDegreeCover

open BorceaVariance FiniteCells FiniteExclusions

private theorem unscale {a A r R : ℝ} (ha : 0≤a) (hA : 0<A) (h : a≤A) (hR : 0<R)
    (floor : 2*A*R≤2*a*r) : R≤r := by
  have ap : 0<a := by
    by_contra! h'
    rw [le_antisymm h' ha, mul_zero,zero_mul] at floor
    exact (mul_pos (mul_pos (by norm_num) hA) hR).not_ge floor
  apply (mul_le_mul_iff_right₀ (mul_pos (by norm_num : (0:ℝ)<2) ap)).mp
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤2)) hR.le).trans floor

/-- The distance and covariance conditions also retain the real part of the
reciprocal mean. Either row can supply a positive signed lower bound. -/
theorem Configuration.realFloor_geometric {m : ℕ} (hm : 0<m) (w : Configuration m)
    (c : Cell) (hc : w.inCell c) {V R : ℝ} (hV : secondMoment w.critical≤V)
    (hal : (0:ℝ)≤c.a.lo) (hrl : (0:ℝ)≤c.r.lo) (hah : 0<(c.a.hi:ℝ)) (hR : 0<R)
    (test : 2*(c.a.hi:ℝ)*R ≤
      (c.a.lo:ℝ)^2+(c.r.lo:ℝ)^2-max 0 ((c.a.hi:ℝ)^2+V-1)*(1-(c.s.lo:ℝ)) ∨
      2*(c.a.hi:ℝ)*R ≤ 1+(c.a.lo:ℝ)^2*(c.r.lo:ℝ)^2-V*((c.s.hi:ℝ)-(c.r.lo:ℝ)^2)) :
    R≤(mean w.q).re := by
  have al := pow_le_pow_left₀ hal hc.1.1 2
  have ah := pow_le_pow_left₀ w.nonneg hc.1.2 2
  have rl := pow_le_pow_left₀ hrl hc.2.1.1 2
  have hV0 := (QuadraticTangZhang.secondMoment_nonneg w.critical).trans hV
  have hs := (secondMoment_reciprocal_lt_one hm w.a w.critical w.far).le
  apply unscale w.nonneg hah hc.1.2 hR
  rcases test with h | h
  · have H := reciprocal_moment_A_distance hm w.a w.critical w.centered w.far hV
    rw [norm_sub_real_sq] at H
    have v : w.a^2+V-1≤max 0 ((c.a.hi:ℝ)^2+V-1) := (by linarith : w.a^2+V-1≤(c.a.hi:ℝ)^2+V-1).trans (le_max_right _ _)
    have B := mul_le_mul v (sub_le_sub_left hc.2.2.1.1 1) (sub_nonneg.mpr hs) (le_max_left _ _)
    change ‖mean w.q‖^2-2*w.a*(mean w.q).re+w.a^2 ≤ (w.a^2+V-1)*(1-secondMoment w.q) at H
    linarith only [h,H,al,rl,B]
  · have H := reciprocal_moment_B hm w.a w.critical w.centered
      (fun j => norm_pos_iff.mp (zero_lt_one.trans (w.far j))) hV
    rw [norm_one_sub_real_mul_sq] at H
    change 1-2*w.a*(mean w.q).re+w.a^2*‖mean w.q‖^2 ≤ V*(secondMoment w.q-‖mean w.q‖^2) at H
    have B := mul_le_mul_of_nonneg_left (sub_le_sub hc.2.2.1.2 rl) hV0
    have U := mul_le_mul al rl (sq_nonneg _) (sq_nonneg _)
    linarith only [h,H,B,U]

/-- The individual reciprocal lower radius supplies the third real-mean
refinement. A rational lower bound for its square root suffices. -/
theorem Configuration.realFloor_radial {m : ℕ} (hm : 0<m) (w : Configuration m)
    (c : Cell) (hc : w.inCell c) {L : ℝ} (hL : 0<L)
    (hL2 : L^2≤1-(m:ℝ)*(1-(c.s.lo:ℝ))) :
    (c.a.lo:ℝ)-(1-(c.s.lo:ℝ))/L≤(mean w.q).re := by
  have hs : secondMoment w.q≤1 := (secondMoment_reciprocal_lt_one hm w.a w.critical w.far).le
  have delta := sub_nonneg.mpr hs
  have Δ := sub_le_sub_left hc.2.2.1.1 1
  have lower : L^2≤1-(m:ℝ)*(1-secondMoment w.q) :=
    hL2.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left Δ (Nat.cast_nonneg (α:=ℝ) m)) 1)
  have den := (sq_pos_of_pos hL).trans_le lower
  have h := finite_radial_mean_bound hm w.a w.critical w.centered w.far (by
    change (m:ℝ)*(1-secondMoment w.q)<1
    linarith only [den])
  change ‖(w.a:ℂ)-mean w.q‖^2≤(1-secondMoment w.q)^2/(1-(m:ℝ)*(1-secondMoment w.q)) at h
  have sq := (mul_le_mul_of_nonneg_left lower (sq_nonneg ‖(w.a:ℂ)-mean w.q‖)).trans ((le_div_iff₀ den).mp h)
  rw [← mul_pow] at sq
  have scaled := (sq_le_sq₀ (mul_nonneg (norm_nonneg _) hL.le) delta).mp sq
  have mag := (le_div_iff₀ hL).mpr (scaled.trans Δ)
  have re := Complex.re_le_norm ((w.a:ℂ)-mean w.q)
  rw [Complex.sub_re,Complex.ofReal_re] at re
  linarith only [hc.1.1,mag,re]

end Borcea.LowDegreeCover
