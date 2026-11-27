import Borcea.EndpointShiftedPrimitive

namespace Borcea
open BorceaVariance

private theorem angular_norm_sq (a : ℝ) (w : ℂ) :
    ‖1-(a:ℂ)*w‖^2 = (1-a*w.re)^2+(a*w.im)^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp
  ring

/-- Quantitative convexity of the factor modulus along the marked segment. -/
private theorem angular_chord_core {a t K c : ℝ} (ha : 0 ≤ a) (ha1 : 2*(1+a)≤K) (hc : 0≤c) (hCK : c*K^2≤2)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    ‖1-((a*t:ℝ):ℂ)*w‖ ≤ (1-t)+t*‖1-(a:ℂ)*w‖-
      c*t*(1-t)*(a*w.im)^2 := by
  let A := ‖1-(a:ℂ)*w‖
  let B := ‖1-((a*t:ℝ):ℂ)*w‖
  let D := 1-t+t*A
  let y := a*w.im
  let E := 1-a*w.re
  have hwre : |w.re| ≤ 1 := (Complex.abs_re_le_norm w).trans hw
  have hAre : E ≤ A := by
    have := Complex.re_le_norm (1-(a:ℂ)*w)
    simpa [E,A] using this
  have hA : A ≤ 1+a := by
    have := norm_sub_le (1:ℂ) ((a:ℂ)*w)
    simp only [norm_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg ha] at this
    linarith only [this,mul_le_of_le_one_right ha hw]
  have hA' : A^2 = E^2+y^2 := angular_norm_sq a w
  have hE : E ≤ 1+a := by dsimp [E]; nlinarith only [mul_le_mul_of_nonneg_left (abs_le.mp hwre).1 ha]
  have hA0 : 0 ≤ A := norm_nonneg _
  have hD : D ≤ 1+a := by
    dsimp only [D]
    nlinarith only [mul_le_mul_of_nonneg_left hA ht,mul_le_of_le_one_right ha ht1]
  have hBt : B ≤ D := by
    have eq : 1-((a*t:ℝ):ℂ)*w = ((1-t:ℝ):ℂ)*1+(t:ℂ)*(1-(a:ℂ)*w) := by push_cast; ring
    dsimp only [B,D,A]
    rw [eq]
    simpa only [mul_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr ht1),Real.norm_of_nonneg ht]
      using norm_add_le ((1-(t:ℝ):ℝ):ℂ) ((t:ℂ)*(1-(a:ℂ)*w))
  have hvec : B^2 = (1-t+t*E)^2 + (t*y)^2 := by
    dsimp only [B,y,E]
    rw [angular_norm_sq]; ring
  have hsq : D^2-B^2 = 2*t*(1-t)*(A-E) := by
    dsimp only [D]
    rw [hvec]
    linear_combination t^2*hA'
  have hy : y^2 ≤ K*(A-E) := by
    nlinarith only [hA',mul_nonneg (sub_nonneg.mpr hAre)
      (show 0 ≤ K-(A+E) by linarith only [hE,hA,ha1])]
  have hdiff : D^2-B^2 ≤ K*(D-B) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hBt)
      (show 0 ≤ K-(D+B) by linarith only [hD,hBt,ha1])]
  have hT : 0 ≤ t*(1-t) := mul_nonneg ht (sub_nonneg.mpr ht1)
  have hK : 0 ≤ K := by linarith
  have hfirst : 2*t*(1-t)*y^2 ≤ K^2*(D-B) := by
    nlinarith only [mul_le_mul_of_nonneg_left hy hT,mul_le_mul_of_nonneg_left hdiff hK,
      congrArg (fun z : ℝ => K*z) hsq]
  change B ≤ D-c*t*(1-t)*y^2
  nlinarith only [mul_le_mul_of_nonneg_left hfirst hc,mul_le_mul_of_nonneg_right hCK (sub_nonneg.mpr hBt)]

theorem endpoint_angular_chord {a t : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1/1000)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    ‖1-((a*t:ℝ):ℂ)*w‖ ≤ (1-t)+t*‖1-(a:ℂ)*w‖-
      (498/1000:ℝ)*t*(1-t)*(a*w.im)^2 := angular_chord_core (K:=2002/1000) ha (by linarith) (by norm_num) (by norm_num) ht ht1 w hw

/-- The averaged chord gains a factor uniformly in the transverse second moment. -/
theorem endpoint_angular_factor_bound {m : ℕ} (hm : 0 < m) (q : Fin m → ℂ)
    (hq : ∀ j, ‖q j‖ ≤ 1) {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1/1000)
    (hae : factorMean q a 1 ≤ 1) {I : ℝ} (hI : I*(m:ℝ) ≤ ∑ j, (q j).im^2)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    factorMean q a t ≤ 1-(498/1000:ℝ)*I*a^2*t*(1-t) := by
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => endpoint_angular_chord ha ha1 ht ht1 (q j) (hq j))
  simp only [mul_pow,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,←mul_assoc,←Finset.mul_sum] at hsum
  simp only [factorMean,Complex.ofReal_one,mul_one,div_le_one hmR] at hae
  simp only [factorMean,←Complex.ofReal_mul,div_le_iff₀ hmR]
  have hT : 0 ≤ a^2*t*(1-t) := mul_nonneg (mul_nonneg (sq_nonneg a) ht) (sub_nonneg.mpr ht1)
  nlinarith only [hsum,mul_le_mul_of_nonneg_left hae ht,mul_le_mul_of_nonneg_left hI hT,mul_nonneg hmR.le hT]


theorem endpoint_angular_factor_cap {m : ℕ} (hm : 0 < m) (q : Fin m → ℂ)
    (hq : ∀ j, ‖q j‖ ≤ 1) {a K c : ℝ} (ha : 0 ≤ a) (hK : 2*(1+a)≤K) (hc : 0≤c) (hcK : c*K^2≤2)
    (hae : factorMean q a 1 ≤ 1) {I : ℝ} (hI : I*(m:ℝ) ≤ ∑ j, (q j).im^2)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    factorMean q a t ≤ 1-c*I*a^2*t*(1-t) := by
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => angular_chord_core ha hK hc hcK ht ht1 (q j) (hq j))
  simp only [mul_pow,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,←mul_assoc,←Finset.mul_sum] at hsum
  simp only [factorMean,Complex.ofReal_one,mul_one,div_le_one hmR] at hae
  simp only [factorMean,←Complex.ofReal_mul,div_le_iff₀ hmR]
  have hT : 0 ≤ a^2*t*(1-t) := mul_nonneg (mul_nonneg (sq_nonneg a) ht) (sub_nonneg.mpr ht1)
  nlinarith only [hsum,mul_le_mul_of_nonneg_left hae ht,mul_le_mul_of_nonneg_left hI (mul_nonneg hc hT)]


theorem endpoint_hundredth_angular_bound {m : ℕ} (hm : 0 < m) (q : Fin m → ℂ)
    (hq : ∀ j, ‖q j‖ ≤ 1) {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1/100)
    (hae : factorMean q a 1 ≤ 1) {I : ℝ} (hI : I*(m:ℝ) ≤ ∑ j, (q j).im^2)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    factorMean q a t ≤ 1-(49/100:ℝ)*I*a^2*t*(1-t) := endpoint_angular_factor_cap hm q hq ha (K:=202/100) (by linarith) (by norm_num) (by norm_num) hae hI ht ht1

theorem endpoint_angular_factor_shape {m : ℕ} (hm : 0 < m) (q : Fin m → ℂ)
    (hq : ∀ j, ‖q j‖ ≤ 1) {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1/100)
    (hae : factorMean q a 1 ≤ 1) (hI : (9/100:ℝ)*(m:ℝ) ≤ ∑ j, (q j).im^2)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    factorMean q a t ≤ 1-(44/1000:ℝ)*a^2*t*(1-t) := by
  have he := endpoint_hundredth_angular_bound hm q hq ha ha1 hae hI ht ht1
  have h0 := mul_nonneg (mul_nonneg (sq_nonneg a) ht) (sub_nonneg.mpr ht1)
  nlinarith only [he,h0]

end Borcea
