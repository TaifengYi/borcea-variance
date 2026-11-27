import Borcea.EndpointTenthPickBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace Borcea
open Set MeasureTheory

/-- Scalar constraints on a high-angular physical tenth-disk witness. The
rational interval replay uses only these constraints. -/
structure TenthFockReplay (X I : ℝ) where
  ρ : ℝ
  b : ℝ
  f : ℝ → ℝ
  signed : ℝ → ℝ
  weight : ℝ → ℝ
  real_lower : I*(5/11) ≤ ρ
  real_upper : ρ ≤ 69/100
  imag_nonneg : 0 ≤ b
  imag_upper : b ≤ I+55/100-2/X
  continuous_f : Continuous f
  nonneg_f : ∀ t, 0≤f t
  continuous_weight : Continuous weight
  nonneg_weight : ∀ t ∈ Icc (0:ℝ) 1, 0≤weight t
  weight_bound : ∀ t ∈ Icc (0:ℝ) 1, weight t≤t/(1-t/10)
  chord : ∀ t ∈ Icc (0:ℝ) 1, f t ≤ Real.exp (-(X*(413/1000*I*t*(1-t))))
  cubic : ∀ t ∈ Icc (0:ℝ) 1,
    f t ≤ Real.exp (-(X*(ρ*t+(495/1000-I)*t^2-t^3/27)))
  ordinary_fock : ∀ t ∈ Icc (0:ℝ) 1, ∀ k : ℝ, 0<k → k≤7/5 →
    f t ≤ Real.exp (1+k/10+X*((1-t)^2+k^2)/2)*
      probePick |1-X*t*(1-t)| (t/k)/(100*X)
  signed_fock : ∀ t ∈ Icc (0:ℝ) 1, ∀ k : ℝ, 0<k → k≤7/5 →
    signed t ≤ Real.exp (1+k/10+X*((1-t)^2+k^2)/2)*
      probePick (Real.sqrt ((1+X*t*(ρ-1+t))^2+(X*t*b)^2)) (t/k)/(100*X)
  primitive : ∀ H ∈ Icc (0:ℝ) 1, 1≤signed H+X*(∫ t in (0:ℝ)..H, weight t*f t)

end Borcea

