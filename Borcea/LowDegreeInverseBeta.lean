import Borcea.LowDegreeCoefficientBounds

namespace Borcea.LowDegreeCover

open BorceaVariance FiniteCells FiniteExclusions

/-- Rule 2, including the face where the variance cap alone is too small. -/
theorem Configuration.inverse_radius {m : ℕ} (hm : 0<m) (w : Configuration m)
    (c : Cell) (hc : w.inCell c) {V : ℝ} (hV : secondMoment w.critical≤V) :
    1≤(c.a.hi:ℝ)^2+V ∧ 1≤(c.s.hi:ℝ)*((c.a.hi:ℝ)^2+V) := by
  have f := feasible_of_critical_family hm w.a w.nonneg w.critical w.centered
    (fun j=>(w.far j).le) hV
  have va := (QuadraticTangZhang.secondMoment_nonneg w.critical).trans hV
  have v : 0≤w.a^2+V := add_nonneg (sq_nonneg _) va
  have av : w.a^2+V≤(c.a.hi:ℝ)^2+V := add_le_add (pow_le_pow_left₀ w.nonneg hc.1.2 2) le_rfl
  have h1 := mul_le_mul_of_nonneg_right f.second_le_one v
  have h2 := mul_le_mul hc.2.2.1.2 av v
    ((QuadraticTangZhang.secondMoment_nonneg w.q).trans hc.2.2.1.2)
  exact ⟨(f.inverse.trans (by simpa only [one_mul] using h1)).trans av,f.inverse.trans h2⟩

/-- Rule 13. A negative upper endpoint for the beta polynomial contradicts
the nonnegative sum of squared critical factors. -/
theorem Configuration.beta_upper_nonneg {m : ℕ} (hm : 0<m) (w : Configuration m)
    {H A x : ℝ} (hH : H≤2*w.a*(mean w.q).re-w.a^2*secondMoment w.q)
    (hA : A≤w.a^2*secondMoment w.q) (hx : 0≤x) (hx1 : x≤1) :
    0≤1-H*x-A*x*(1-x) := by
  have betaPos := beta_nonneg hm w.q w.a x
  unfold beta at betaPos
  linarith only [betaPos,mul_le_mul_of_nonneg_right hH hx,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hx) (sub_nonneg.mpr hx1)]

end Borcea.LowDegreeCover
