import Borcea.ExteriorGaussianIntegral

namespace Borcea
open Set MeasureTheory

/-- A cubic antiderivative bounds the polynomial majorant in the rescaled
integration-by-parts argument. -/
private theorem gaussian_parts_scalar {F T A B K G l₀ l₁ l₂ l₃ Z : ℝ} (hF : 0<F) (hT : 0≤T)
    (hl₀ : 0≤l₀) (hl₁ : 0≤l₁) (hl₂ : 0≤l₂) (hl₃ : 0≤l₃)
    (ha4 : A≤2*F*l₃) (ha3 : A≤2*F*l₂) (ha2 : B≤2*F*l₁-3*l₃)
    (ha1 : 2*l₂≤2*F*l₀) (ha0 : l₁≤K) (hG : 0≤G) (hπ : Real.pi≤4*G^2*F)
    (hZ : l₀+K*G≤Z) :
    (∫t in 0..T, (A*t^3+A*t^4+B*t^2)*Real.exp (-F*t^2)) ≤ Z := by
  let g (t : ℝ) := Real.exp (-F*t^2)
  let l (t : ℝ) := l₀+l₁*t+l₂*t^2+l₃*t^3
  let d (t : ℝ) := (2*F*t*l t-(l₁+2*l₂*t+3*l₃*t^2))*g t
  have deriv (t : ℝ) : HasDerivAt (fun t => -(l t*g t)) (d t) t := by
    have ht := hasDerivAt_id t
    have hp := (((ht.const_mul l₁).const_add l₀).add ((ht.fun_pow 2).const_mul l₂)).add
      ((ht.fun_pow 3).const_mul l₃)
    have hg := ((ht.fun_pow 2).const_mul (-F)).exp
    convert (hp.mul hg).neg using 1 <;> first | rfl | (dsimp [l,g,d]; ring)
  have hgd : Continuous d := by dsimp [d,l,g]; fun_prop
  have hgc : Continuous g := by dsimp [g]; fun_prop
  have hlb := intervalIntegral.integral_mono_on (μ:=volume) hT
    ((by fun_prop : Continuous (fun t : ℝ => (A*t^3+A*t^4+B*t^2)*Real.exp (-F*t^2))).intervalIntegrable _ _)
    ((hgd.add (hgc.const_mul K)).intervalIntegrable _ _) (fun t ht => by
      change (A*t^3+A*t^4+B*t^2)*g t ≤ d t+K*g t
      dsimp only [d,l]
      rw [←add_mul]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      nlinarith only [mul_le_mul_of_nonneg_right ha4 (pow_nonneg ht.1 4),
        mul_le_mul_of_nonneg_right ha3 (pow_nonneg ht.1 3),mul_le_mul_of_nonneg_right ha2 (sq_nonneg t),
        mul_le_mul_of_nonneg_right ha1 ht.1,ha0])
  simp only [Pi.add_apply] at hlb
  rw [intervalIntegral.integral_add (hgd.intervalIntegrable _ _) ((hgc.const_mul K).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => deriv t)
      (hgd.intervalIntegrable _ _)] at hlb
  have hgm : (∫t in 0..T,g t) ≤ G := by
    rw [intervalIntegral.integral_of_le hT]
    have hi : IntegrableOn g (Ioi 0) := (integrable_exp_neg_mul_sq hF).integrableOn
    apply (setIntegral_mono_set hi (ae_restrict_of_forall_mem measurableSet_Ioi (fun t _ => (Real.exp_pos _).le))
      (Filter.Eventually.of_forall (fun _ hx => hx.1))).trans
    rw [show (∫ t in Ioi 0,g t)=Real.sqrt (Real.pi/F)/2 from integral_gaussian_Ioi _]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    apply (Real.sqrt_le_left (by positivity)).mpr
    apply (div_le_iff₀ hF).mpr
    linarith only [hπ]
  have hEnd : 0≤l T*g T := by dsimp [l,g]; positivity
  have hg0 : l 0*g 0=l₀ := by simp [l,g]
  rw [hg0] at hlb
  linarith only [hlb,hEnd,mul_le_mul_of_nonneg_left hgm (hl₁.trans ha0),hZ]

private theorem gaussian_parts_edge {F T K : ℝ} (hF : 0≤F) (hK : 0≤K)
    (h1 : 82/100≤K*F) (h2 : 41/800≤K*F^2/2) :
    41/100*T^3*Real.exp (-F*T^2) ≤ K := by
  rw [show -F*T^2=-(F*T^2) by ring,Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  have he := Real.quadratic_le_exp_of_nonneg (mul_nonneg hF (sq_nonneg T))
  nlinarith only [mul_le_mul_of_nonneg_left he hK,sq_nonneg (T^2-4*T),
    mul_le_mul_of_nonneg_right h1 (sq_nonneg T),mul_le_mul_of_nonneg_right h2 (show 0≤T^4 by positivity),hK]

theorem gaussian_parts_majorant_19 {T : ℝ} (hT : 0≤T) :
    41/100*T^3*Real.exp (-(19/100)*T^2) +
      (∫t in 0..T, (41/100*t^3+41/100*t^4+123/100*t^2)*Real.exp (-(19/100)*t^2))≤36 := by
  have hi := gaussian_parts_scalar (F:=19/100) (A:=41/100) (B:=123/100) (K:=12) (G:=21/10)
    (l₀:=57/10) (l₁:=12) (l₂:=108/100) (l₃:=108/100) (Z:=31) (by norm_num) hT
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by linarith [Real.pi_lt_d2]) (by norm_num)
  exact (add_le_add (gaussian_parts_edge (T:=T) (K:=5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) hi).trans (by norm_num)

theorem gaussian_parts_majorant_33 {T : ℝ} (hT : 0≤T) :
    41/100*T^3*Real.exp (-(33/100)*T^2) +
      (∫t in 0..T, (41/100*t^3+41/100*t^4+123/100*t^2)*Real.exp (-(33/100)*t^2))≤13 := by
  have hi := gaussian_parts_scalar (F:=33/100) (A:=41/100) (B:=123/100) (K:=19/4) (G:=31/20)
    (l₀:=192/100) (l₁:=19/4) (l₂:=63/100) (l₃:=63/100) (Z:=10) (by norm_num) hT
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by linarith [Real.pi_lt_d2]) (by norm_num)
  exact (add_le_add (gaussian_parts_edge (T:=T) (K:=3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) hi).trans (by norm_num)

theorem gaussian_parts_majorant_25 {T : ℝ} (hT : 0≤T) :
    41/100*T^3*Real.exp (-(25/100)*T^2) +
      (∫t in 0..T, (41/100*t^3+41/100*t^4+123/100*t^2)*Real.exp (-(25/100)*t^2))≤21 := by
  have hi := gaussian_parts_scalar (F:=25/100) (A:=41/100) (B:=123/100) (K:=74/10) (G:=178/100)
    (l₀:=328/100) (l₁:=74/10) (l₂:=82/100) (l₃:=82/100) (Z:=17) (by norm_num) hT
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by linarith [Real.pi_lt_d2]) (by norm_num)
  exact (add_le_add (gaussian_parts_edge (T:=T) (K:=4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) hi).trans (by norm_num)


theorem gaussian_parts_majorant_29 {T : ℝ} (hT : 0≤T) :
    41/100*T^3*Real.exp (-(29/100)*T^2) +
      (∫t in 0..T, (41/100*t^3+41/100*t^4+123/100*t^2)*Real.exp (-(29/100)*t^2))≤16 := by
  have hi := gaussian_parts_scalar (F:=29/100) (A:=41/100) (B:=123/100) (K:=58/10) (G:=165/100)
    (l₀:=245/100) (l₁:=58/10) (l₂:=71/100) (l₃:=71/100) (Z:=13) (by norm_num) hT
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by linarith [Real.pi_lt_d2]) (by norm_num)
  exact (add_le_add (gaussian_parts_edge (T:=T) (K:=3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) hi).trans (by norm_num)


end Borcea
