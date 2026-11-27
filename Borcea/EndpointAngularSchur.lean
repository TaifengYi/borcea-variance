import Borcea.EndpointSignedAngularDenominator
namespace Borcea

/-- A weighted angular third moment bound for reciprocals in the unit disk. -/
theorem signed_angular_schur {m : ℕ} (q : Fin m→ℂ) (hq : ∀i, ‖q i‖≤1)
    (k : ℝ) :
    -(∑ i,(q i).re*(q i).im^2) ≤
      (1-2*k)*(∑ i,(q i).im^2)+k^2*((m:ℝ)-∑ i,(q i).re) := by
  have atom (x y : ℝ) (hn : x^2+y^2≤1) :
      -(x*y^2)≤(1-2*k)*y^2+k^2*(1-x) := by
    have x1 : x≤1 := by nlinarith only [hn,sq_nonneg y,sq_nonneg (x-1)]
    by_cases h : 0≤2*k-1-x
    · have prod := mul_le_mul_of_nonneg_right (show y^2≤1-x^2 by linarith only [hn]) h
      nlinarith only [prod,mul_nonneg (sq_nonneg (k-1-x)) (sub_nonneg.mpr x1)]
    · nlinarith only [mul_nonneg (neg_nonneg.mpr (le_of_not_ge h)) (sq_nonneg y),
        mul_nonneg (sq_nonneg k) (sub_nonneg.mpr x1)]
  have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ => atom (q i).re (q i).im (by
    have n := pow_le_pow_left₀ (norm_nonneg _) (hq i) 2
    rw [Complex.sq_norm,Complex.normSq_apply] at n
    nlinarith only [n])
  simpa only [Finset.sum_neg_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using h

/-- The normalized angular fraction decreases the endpoint chord denominator. -/
theorem schur_angular_drift {m : ℕ} (q : Fin m→ℂ) (hq : ∀i,‖q i‖≤1)
    {a J R k : ℝ} (ha : 0<a) (hJ : 0<J) (hk : 0≤k) (hk1 : k≤1)
    (hkm : k*(m:ℝ)≤J) (hr : 0≤R) (hEnd : ∑i,‖1-(a:ℂ)*q i‖≤m)
    (hy : ∑i,(q i).im^2=J) (hR : ∑i,(q i).re=R) :
    a*J≤R*(2+a^2/2+2*a*(1-k)) := by
  have h := signed_angular_schur q hq k
  rw [hy,hR] at h
  have t : -(∑i,(q i).re*(q i).im^2) ≤ J*(1-k) := by
    nlinarith only [h,mul_le_mul_of_nonneg_left hkm hk,mul_nonneg (sq_nonneg k) hr]
  have e := endpoint_signed_angular_denominator q hq ha hJ hEnd hy hR t
  have p : 0≤a*(1-k) := mul_nonneg ha.le (sub_nonneg.mpr hk1)
  have sq : Real.sqrt (1+2*a*(1-k)+a^2)≤1+a*(1-k)+a^2/2 :=
    (Real.sqrt_le_left (by linarith only [p,sq_nonneg a])).mpr
      (by nlinarith only [sq_nonneg (a*(1-k)+a^2/2)])
  exact e.trans (mul_le_mul_of_nonneg_left (by linarith only [sq]) hr)

end Borcea
