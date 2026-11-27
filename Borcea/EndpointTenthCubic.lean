import Borcea.EndpointSmallAngularProduct

namespace Borcea
open BorceaVariance

/-- The signed phase at a fixed time, with the full real reciprocal mean
and the third-order logarithmic remainder at that time. -/
theorem tenth_signed_cubic {m : ℕ} (q : Fin m→ℂ) (hq : ∀ j, ‖q j‖≤1)
    {a t I s ρ : ℝ} (ha : 0≤a) (ha1 : a≤1/10) (ht : 0≤t) (ht1 : t≤1) (hI0 : 0<I)
    (hI : ∑j, (q j).im^2=(m:ℝ)*I) (hs : s*(m:ℝ)≤∑j,‖q j‖^2)
    (hρ : (m:ℝ)*a*ρ≤∑j,(q j).re) :
    ‖originProduct q a t‖≤Real.exp (-((m:ℝ)*a^2*(ρ*t+(s/2-I-a*t/(3*(1-a*t)))*t^2))) := by
  rcases ht.eq_or_lt with h0|ht'
  · rw [←h0]; simp [originProduct,QuadraticTangZhang.originProduct]
  have hu : a*t≤1/10 := (mul_le_of_le_one_right ha ht1).trans ha1
  have hden : 0<1-a*t := by linarith
  let η := a*t/(3*(1-a*t))
  have hK : 1≤1/(1-a*t)*(1-a*t) := by rw [div_mul_cancel₀ _ hden.ne']
  have hη : 1/(1-a*t)*(a*t) ≤ 3*η := by dsimp only [η]; field_simp; linarith
  have hM : ρ/(I*t)*(a*t)*((m:ℝ)*I) ≤ ∑j,(q j).re := by
    apply le_trans _ hρ
    apply le_of_eq
    field_simp
  have h := small_angular_signed_core q hq (mul_nonneg ha ht) hu (K:=1/(1-a*t)) (by positivity)
    hK hη (by norm_num : (0:ℝ)≤1) le_rfl hI (c:=s/2-η) (by linarith only [hs]) hM
  have hF : originProduct q (a*t) 1=originProduct q a t := by
    simp [originProduct,QuadraticTangZhang.originProduct,Complex.ofReal_mul]
  rw [hF] at h
  apply h.trans_eq
  congr 1
  dsimp only [η]
  field_simp
  ring

end Borcea


