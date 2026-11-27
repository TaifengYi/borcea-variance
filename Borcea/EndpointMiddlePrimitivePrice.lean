import Borcea.EndpointMiddleAdjointBounds

namespace Borcea

/-- Optimization of the physical primitive price as a function of the mark.
At the maximum of the squared drift factor, twice the radius is one. -/
theorem adjoint_primitive_radius_price {m : ℕ} {W a R N K : ℝ} (hk : 0<K) (hm : K^2≤(m:ℝ))
    (_hW0 : 0≤W) (hW : W≤m) (ha : 0<a) (hN : 0≤N)
    (hsize : a*N^2≤2*(m:ℝ)*R) (hR : R≤(m:ℝ)/100) :
    (Real.sqrt W+N)/((m:ℝ)+1)*(a*Real.exp (1-a))≤1/K+1/6 := by
  have hm0 : 0≤(m:ℝ) := Nat.cast_nonneg _
  have hroot : Real.sqrt W≤(m:ℝ)/K := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    rw [div_pow,le_div_iff₀ (sq_pos_of_pos hk)]
    nlinarith only [mul_le_mul hW hm (sq_nonneg K) hm0]
  have hsize' : a*N^2≤(m:ℝ)^2/50 := by nlinarith only [hsize,mul_le_mul_of_nonneg_left hR hm0]
  have am : a*Real.exp (1-a)≤1 := by
    rw [show 1-a=-(a-1) by ring,Real.exp_neg,←div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    linarith only [Real.add_one_le_exp (a-1)]
  have dam : 2*a*Real.exp (1-2*a)≤1 := by
    rw [show 1-2*a= -(2*a-1) by ring,Real.exp_neg,←div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    linarith only [Real.add_one_le_exp (2*a-1)]
  have hex : Real.exp (1-a)^2=Real.exp 1 * Real.exp (1-2*a) := by
    rw [←Real.exp_add,←Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hb : a*(Real.exp (1-a))^2 ≤ Real.exp 1/2 := by
    rw [hex]
    nlinarith only [mul_le_mul_of_nonneg_left dam (Real.exp_pos 1).le]
  have hn : N*(a*Real.exp (1-a))≤(m:ℝ)/6 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    have hs := mul_le_mul hsize' hb (mul_nonneg ha.le (sq_nonneg _)) (by positivity)
    nlinarith only [hs,mul_le_mul_of_nonneg_right Real.exp_one_lt_d9.le (sq_nonneg (m:ℝ)),sq_nonneg (m:ℝ)]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0<(m:ℝ)+1)]
  have hinv : 0≤1/K := by positivity
  simp only [div_eq_mul_inv,one_mul] at *
  nlinarith only [mul_le_mul_of_nonneg_left am (Real.sqrt_nonneg W),hroot,hn,hm0,hinv]

end Borcea

