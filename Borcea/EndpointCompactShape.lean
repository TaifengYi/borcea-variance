import Borcea.EndpointInnerHighIntegral
import Borcea.EndpointShiftedPrimitive

namespace Borcea
open BorceaVariance

/-- On the first part of the segment the positive reciprocal drift gives a
linear gap. Convexity supplies the terminal gap on the remaining part. -/
theorem compact_drift_shape {m : ℕ} (hm : 0 < m) (q : Fin m → ℂ)
    {a ε d : ℝ} (hd : 0<d) (hd1 : d≤1) (he : 0≤ε) (ha : d≤a-ε) (hε : ε<a)
    (hμ : d ≤ (mean q).re) (hs : secondMoment q ≤ 1) (hend : factorMean q a 1 ≤ 1)
    (hdA : d<a) :
    (∀ t ∈ Set.Icc (0:ℝ) 1, factorMean q (a-ε) t ≤ 1-(a-ε)*d/2*t ∨
      factorMean q (a-ε) t ≤ 1-ε*d^2/(2*a)) ∧
      factorMean q (a-ε) 1 ≤ 1-ε*d^2/(2*a) := by
  have ha0 := hd.trans hdA
  have early (u : ℝ) (hu : 0≤u) (hu1 : u≤d) : factorMean q u 1 ≤ 1-u*d/2 := by
    have h1 := factorMean_sq_le_beta hm q u 1
    simp only [beta,one_pow,mul_one] at h1
    have hud := mul_le_one₀ (hu1.trans hd1) hd.le hd1
    apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (by linarith : 0≤1-u*d/2)
    nlinarith only [h1,mul_le_mul_of_nonneg_left hμ hu,
      mul_le_mul_of_nonneg_right hs (sq_nonneg u),mul_le_mul_of_nonneg_left hu1 hu,sq_nonneg (u*d)]
  have hlow := early d hd.le le_rfl
  have late (u : ℝ) (hu : d≤u) (hu1 : u≤a-ε) :
      factorMean q u 1 ≤ 1-ε*d^2/(2*a) := by
    let θ := (a-u)/(a-d)
    have hD := sub_pos.mpr hdA
    have ht0 : 0≤θ := div_nonneg (by linarith) hD.le
    have ht1 : θ≤1 := (div_le_one hD).mpr (by linarith)
    have heq : θ*(a-d)=a-u := div_mul_cancel₀ _ hD.ne'
    have hB := endpoint_factor_chord hm q d a θ ht0 ht1
    rw [show θ*d+(1-θ)*a=u by linarith only [heq]] at hB
    have hE : ε≤θ*a := by nlinarith only [hu1,heq,mul_nonneg ht0 hd.le]
    have hh : factorMean q u 1 ≤ 1-θ*d^2/2 := by
      nlinarith only [hB,mul_le_mul_of_nonneg_left hlow ht0,
        mul_le_mul_of_nonneg_left hend (sub_nonneg.mpr ht1)]
    apply hh.trans
    have hx : ε*d^2/(2*a) ≤ θ*d^2/2 := (div_le_iff₀ (by positivity)).mpr
      (by nlinarith only [mul_le_mul_of_nonneg_right hE (sq_nonneg d)])
    linarith
  refine ⟨?_,late _ ha le_rfl⟩
  intro t ht
  rw [show factorMean q (a-ε) t = factorMean q ((a-ε)*t) 1 by simp [factorMean,Complex.ofReal_mul]]
  by_cases hb : (a-ε)*t ≤ d
  · exact Or.inl ((early _ (mul_nonneg (sub_nonneg.mpr hε.le) ht.1) hb).trans_eq (by ring))
  · exact Or.inr (late _ (le_of_not_ge hb) (mul_le_of_le_one_right (sub_nonneg.mpr hε.le) ht.2))

/-- The far part of the segment has exponentially small deleted-product cost. -/
theorem compact_terminal_small {m : ℕ} (hm : 10^31 ≤ m) {k : ℝ} (hk : 0≤k)
    (hgap : 1/10^27 ≤ 1-k) : (m:ℝ)*k^(m-1) ≤ 1/1000 := by
  let g : ℝ := 1/10^27
  have hmr : (10:ℝ)^31 ≤ m := by exact_mod_cast hm
  have hm1 : 1≤m := by omega
  have h0 : 0≤((m-1:ℕ):ℝ) := by positivity
  have hg : 0≤g := by norm_num [g]
  have hbase : k ≤ Real.exp (-g) := by dsimp only [g]; linarith [Real.add_one_le_exp (-(1/10^27))]
  have hp := pow_le_pow_left₀ hk hbase (m-1)
  rw [← Real.exp_nat_mul,mul_neg,Real.exp_neg] at hp
  apply (mul_le_mul_of_nonneg_left hp (by positivity : 0≤(m:ℝ))).trans
  rw [←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  have hscale : (10:ℝ)^40 ≤ Real.exp (400:ℝ) := by
    calc _ ≤ (Real.exp 10)^40 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 10]) _
         _ = _ := by rw [←Real.exp_nat_mul]; norm_num
  have hs : 400 + (m:ℝ)*g/2 ≤ ((m-1:ℕ):ℝ)*g := by
    rw [Nat.cast_sub hm1,Nat.cast_one]; dsimp only [g]; linarith
  have hb := mul_le_mul hscale (Real.add_one_le_exp ((m:ℝ)*g/2))
    (by positivity : 0≤(m:ℝ)*g/2+1) (Real.exp_pos _).le
  rw [←Real.exp_add] at hb
  have hh := hb.trans (Real.exp_le_exp.mpr hs)
  dsimp only [g] at hh
  linarith only [hh,hmr]

end Borcea
