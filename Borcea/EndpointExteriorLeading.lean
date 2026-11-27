import Borcea.EndpointExteriorClearance
import Borcea.EndpointExteriorBeta

namespace Borcea

private noncomputable def endpointScaledCoeff (H p : ℕ) (S : ℝ) (j : ℕ) : ℝ :=
  (p.descFactorial j:ℝ)*S^j/((H+2).ascFactorial j:ℝ)

private theorem endpointScaledCoeff_succ (H p j : ℕ) (S : ℝ) :
    endpointScaledCoeff H p S (j+1) =
      ((p-j:ℕ):ℝ)*S/((H:ℝ)+2+j)*endpointScaledCoeff H p S j := by
  simp only [endpointScaledCoeff,Nat.descFactorial_succ,Nat.ascFactorial_succ,pow_succ,Nat.cast_mul]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

private theorem endpointBetaRow_scaled (H p : ℕ) {S : ℝ} (hS : 0<S) (u : ℂ) :
    endpointBetaRow H p 0 u =
      ∑ j ∈ Finset.range (p+1), (endpointScaledCoeff H p S j:ℂ)*(-u/(S:ℂ))^j := by
  apply Finset.sum_congr rfl
  intro j _
  rw [betaRadialCoeff_rising _ _ _ _ (Nat.zero_le _)]
  simp only [Nat.zero_add,Nat.one_ascFactorial,endpointScaledCoeff,Nat.descFactorial_eq_factorial_mul_choose,div_pow]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr hS.ne']

/-- The finite beta leading row is uniformly separated from zero, including
on a slightly enlarged disk at the natural inverse-collision scale. -/
theorem endpointBeta_leading_lower_wide (H p : ℕ) (hp : 2 ≤ p) (u : ℂ)
    (hu : ‖u‖ ≤ ((H:ℝ)+2)/(p:ℝ)*(1+1/(50*(p:ℝ)))) :
    1/(16*(p:ℝ)) ≤ ‖endpointBetaRow H p 0 u‖ := by
  let s : ℝ := 1+1/(50*(p:ℝ))
  let S := ((H:ℝ)+2)/(p:ℝ)*s
  let r := 1-1/(2*(p:ℝ))
  let c := endpointScaledCoeff H p S
  have pp : (2:ℝ) ≤ p := by exact_mod_cast hp
  have pp' : (0:ℝ)<p := by linarith
  have hH : 0<(H:ℝ)+2 := by positivity
  have hS : 0<S := by dsimp [S,s]; positivity
  have hr : 0≤r := by dsimp [r]; have h := (div_le_one (by positivity : (0:ℝ)<2*p)).mpr (by linarith : (1:ℝ)≤2*p); linarith
  have hr1 : r≤1 := by dsimp [r]; linarith [show (0:ℝ)≤1/(2*p) by positivity]
  have hc (j : ℕ) : 0≤c j := by dsimp [c,endpointScaledCoeff]; positivity
  have h0 : c 0=1 := by simp [c,endpointScaledCoeff]
  have h1 : c 1=s := by
    simp [c,endpointScaledCoeff,S,Nat.ascFactorial]; field_simp
  have hs1 : 1≤s := by dsimp [s]; linarith [show (0:ℝ)≤1/(50*(p:ℝ)) by positivity]
  have h1r : r≤c 1 := h1 ▸ hr1.trans hs1
  have hSratio : (p:ℝ)*S = ((H:ℝ)+2)*s := by dsimp [S]; field_simp
  have hbase : ((p:ℝ)-1)*s/(p:ℝ) ≤ r := by
    dsimp [s,r]
    field_simp
    nlinarith [sq_nonneg (p:ℝ)]
  have hstep (j : ℕ) (hj : j<p) : c (j+2) ≤ r*c (j+1) := by
    rw [show c (j+2) = _ from endpointScaledCoeff_succ H p (j+1) S]
    apply mul_le_mul_of_nonneg_right _ (hc _)
    rw [div_le_iff₀ (by positivity)]
    have hjp : ((p-(j+1):ℕ):ℝ) ≤ (p:ℝ)-1 := by rw [Nat.cast_sub (by omega)]; push_cast; linarith
    have h := (div_le_iff₀ pp').mp hbase
    have hrS : ((p:ℝ)-1)*S ≤ r*((H:ℝ)+2) := by
      apply (mul_le_mul_iff_left₀ pp').mp
      nlinarith only [mul_le_mul_of_nonneg_right h hH.le,congrArg (fun x : ℝ => ((p:ℝ)-1)*x) hSratio]
    nlinarith only [mul_le_mul_of_nonneg_right hjp hS.le,hrS,mul_nonneg hr (Nat.cast_nonneg (α:=ℝ) (j+1))]
  have h2 : 1/3 ≤ c 2 := by
    rw [show c 2 = _ from endpointScaledCoeff_succ H p 1 S]
    change _ ≤ _ * c 1
    rw [h1,Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one]
    have hnum : 1/3 ≤ ((p:ℝ)-1)*S/((H:ℝ)+2+1) := by
      rw [le_div_iff₀ (by positivity)]
      apply (mul_le_mul_iff_left₀ pp').mp
      have hcr := mul_le_mul_of_nonneg_right hs1 (mul_nonneg (show 0≤(p:ℝ)-1 by linarith) hH.le)
      nlinarith only [congrArg (fun x:ℝ => ((p:ℝ)-1)*x) hSratio,hcr,
        mul_nonneg (show 0≤(p:ℝ)-2 by linarith) (Nat.cast_nonneg (α:=ℝ) H),pp,Nat.cast_nonneg (α:=ℝ) H]
    nlinarith only [hnum,mul_le_mul_of_nonneg_left hs1 (show 0≤((p:ℝ)-1)*S/((H:ℝ)+2+1) by linarith)]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hp
  have hz : ‖-u/(S:ℂ)‖ ≤ 1 := by
    rw [norm_div,norm_neg,Complex.norm_real,Real.norm_of_nonneg hS.le,div_le_one hS]; exact hu
  have hEnd : c (k+3)=0 := by
    change endpointScaledCoeff H p S (k+3)=0
    rw [endpointScaledCoeff,Nat.descFactorial_of_lt (show p<k+3 by omega)]
    simp
  have hh := endpointBeta_polynomial_lower k c hr hr1 hc h0 h1r hEnd (fun j hj => hstep j (by omega)) _ hz
  rw [show k+3=p+1 by omega,← endpointBetaRow_scaled H p hS u] at hh
  rw [h1] at hh
  have hm := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hr1)
  have hs : 0≤s-1 := sub_nonneg.mpr hs1
  have hrest := mul_le_mul_of_nonneg_right (add_le_add_left hr1 1) hs
  have hn := mul_le_mul_of_nonneg_right (add_le_add_left hr1 1) (norm_nonneg (endpointBetaRow H p 0 u))
  have he : (1-r)/3-2*(s-1) ≥ 1/(8*(p:ℝ)) := by
    dsimp [r,s]; field_simp; nlinarith
  have eqn : (1:ℝ)/(8*p)=2*(1/(16*p)) := by field_simp <;> norm_num
  nlinarith only [he,hh,hm,hrest,hn,eqn]

/-- The original, smaller disk is included for existing callers. -/
theorem endpointBeta_leading_lower (H p : ℕ) (hp : 2 ≤ p) (u : ℂ)
    (hu : ‖u‖ ≤ ((H:ℝ)+2)/(p:ℝ)*(1+1/(100*(p:ℝ)^2))) :
    1/(16*(p:ℝ)) ≤ ‖endpointBetaRow H p 0 u‖ := by
  have hp₁ : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  apply endpointBeta_leading_lower_wide H p hp u
  apply hu.trans
  gcongr <;> nlinarith [mul_nonneg (sub_nonneg.mpr hp₁) (Nat.cast_nonneg (α:=ℝ) p)]

/-- Below the collision scale, the leading row also controls the unused radius budget. -/
theorem endpointBeta_leading_deficit (H p : ℕ) (hp : 2 ≤ p) {a : ℝ} (ha : 0 < a)
    (u : ℂ) (hu : ‖u‖ ≤ a) (hpa : (p:ℝ)*a ≤ (H:ℝ)+2) :
    1 - (p:ℝ)*a/((H:ℝ)+2) ≤ ‖endpointBetaRow H p 0 u‖ := by
  let r := (p:ℝ)*a/((H:ℝ)+2)
  let c := endpointScaledCoeff H p a
  have hHr : 0 < (H:ℝ)+2 := by positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := (div_le_one hHr).mpr hpa
  have h0 : c 0=1 := by simp [c,endpointScaledCoeff]
  have h1 : c 1=r := by simp [c,r,endpointScaledCoeff,Nat.ascFactorial]
  have hc (j : ℕ) : 0 ≤ c j := by dsimp [c,endpointScaledCoeff]; positivity
  have hstep (j : ℕ) : c (j+2) ≤ r*c (j+1) := by
    rw [show c (j+2) = _ from endpointScaledCoeff_succ H p (j+1) a]
    apply mul_le_mul_of_nonneg_right _ (hc _)
    dsimp only [r]
    rw [div_le_div_iff₀ (by positivity) hHr]
    apply mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le p (j+1)) ha.le) _ hHr.le (by positivity)
    linarith [Nat.cast_nonneg (α:=ℝ) (j+1)]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hp
  have hz : ‖-u/(a:ℂ)‖ ≤ 1 := by
    rw [norm_div,norm_neg,Complex.norm_real,Real.norm_of_nonneg ha.le,div_le_one ha]
    exact hu
  have hEnd : c (k+3)=0 := by
    change endpointScaledCoeff H p a (k+3)=0
    rw [endpointScaledCoeff,Nat.descFactorial_of_lt (show p<k+3 by omega)]
    simp
  have hh := endpointBeta_polynomial_lower k c hr hr1 hc h0 h1.ge hEnd
    (fun j _ => hstep j) _ hz
  rw [show k+3=p+1 by omega,← endpointBetaRow_scaled H p ha u,h1] at hh
  apply (mul_le_mul_iff_right₀ (show 0 < 1+r by linarith)).mp
  nlinarith only [hh,mul_nonneg (sub_nonneg.mpr hr1) (hc 2)]

end Borcea
