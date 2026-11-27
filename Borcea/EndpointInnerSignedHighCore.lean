import Borcea.EndpointInnerSignedHighPhysics

namespace Borcea
open BorceaVariance

/-- Determinant- and displacement-dependent core estimate on the
lower three-fifths of normalized positive drift, uniformly in the mark. -/
theorem EndpointViolation.inner_signed_core_ninety {m : ℕ} (hm : 2000≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hl : 105/1000≤a) (hu : a≤2/5) (hμ : (mean (reciprocalFamily a ζ)).re≤3/5*a) :
    ‖(a:ℂ)*mean (reciprocalFamily a ζ)*jointProduct (fun j=>z (i.succAbove j)) (reciprocalFamily a ζ)‖≤9/100 := by
  let q := reciprocalFamily a ζ
  have hmR : (2000:ℝ)≤m := by exact_mod_cast hm
  have hmN : (2000:ℝ)≤(m:ℝ)+1 := by linarith only [hmR]
  have hmp : 0<(m:ℝ) := by linarith only [hmR]
  have hp := v.radius_pos
  have hi := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2000) hmR
  have hn := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<210)
    (show 210≤((m:ℝ)+1)*a by nlinarith only [mul_le_mul hmN hl (by norm_num) (by positivity : (0:ℝ)≤(m:ℝ)+1)])
  have row (b A D w E : ℝ) (hb : b≤a) (hA : a≤A) (hD : 0<D) (hw : 0≤w)
      (heg : 0≤2/5*b-w) (hgap : D≤2000*(2/5*b-w))
      (hs : 2≤2000*w*(b+w)) (hL : (A+1/210)/D+1/2000≤9/100)
      (hee : Real.exp (-(2000*w^2/4))≤E) (hE : 0≤E) (hS : (A+w)*E+1/2000≤9/100) :
      ‖(a:ℂ)*mean q*jointProduct (fun j=>z (i.succAbove j)) q‖≤9/100 := by
    apply v.signed_core_of_drift_gap (by omega) ζ hζ (D₀:=D) (w:=w) hD hw
    · have h : 2/5*b-w≤a-(mean q).re-w := by change (mean q).re≤3/5*a at hμ;linarith only [hμ,hb]
      exact hgap.trans (mul_le_mul hmR h heg hmp.le)
    · nlinarith only [hs,mul_le_mul_of_nonneg_left hb (mul_nonneg (by norm_num : (0:ℝ)≤2000) hw),
        mul_le_mul_of_nonneg_right hmN (mul_nonneg hw (add_nonneg hp.le hw))]
    · linarith only [hL,hi,div_le_div_of_nonneg_right (add_le_add hA hn) hD.le]
    · have H := (Real.exp_le_exp.mpr (show -((m:ℝ)+1)*w^2/4≤-(2000*w^2/4) by
        nlinarith only [mul_le_mul_of_nonneg_right hmN (sq_nonneg w)])).trans hee
      linarith only [hS,hi,mul_le_mul (add_le_add hA le_rfl) H (Real.exp_pos _).le
        (add_nonneg (hp.le.trans hA) hw)]
  have rate (x E : ℚ) (h : 0≤x) (le : FockArithmetic.expUp (-x)≤E) :
      Real.exp (-(x:ℝ))≤(E:ℝ) := by
    have hh := FockArithmetic.expUp_sound (-x) (by linarith)
    rw [Rat.cast_neg] at hh
    exact hh.trans (Rat.cast_le.mpr le)
  by_cases h : a≤3/25
  · apply row (105/1000) (3/25) 10 (7/200) (11/20) hl h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) _ (by norm_num) (by norm_num)
    norm_num
    simpa using rate (49/80) (11/20) (by norm_num) (by decide +kernel)
  by_cases h' : a≤1/5
  · apply row (3/25) (1/5) 5 (9/200) (73/200) (le_of_not_ge h) h' (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num) (by norm_num)
    norm_num
    simpa using rate (81/80) (73/200) (by norm_num) (by decide +kernel)
  · apply row (1/5) (2/5) 10 (7/100) (1/10) (le_of_not_ge h') hu (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num) (by norm_num)
    norm_num
    simpa using rate (49/20) (1/10) (by norm_num) (by decide +kernel)

end Borcea
