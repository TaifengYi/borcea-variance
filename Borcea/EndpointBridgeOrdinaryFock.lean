import Borcea.EndpointTenthFockProduct
import Borcea.EndpointBridgeRadialCauchy

namespace Borcea
open BorceaVariance Polynomial

/-- Marked ordinary-root Schwarz–Pick bound at every center and trial circle
contained in the unmarked Gaussian disk. -/
theorem EndpointViolation.compact_ordinary_fock_scaled {m : ℕ} (hm : 148≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : a≤1) {t k : ℝ} (ht : 0≤t) (ht1 : t≤1) (hk : 0<k) (hD : a*(1-t+k)≤6/25)
    (γ : ℂ) :
    let mass := (m:ℝ)*a^2
    let x := a*(1-t)
    let P := rootPoly z
    ‖P.derivative.eval (x:ℂ)-(m:ℂ)*(a:ℂ)*γ*P.eval (x:ℂ)‖/((m:ℝ)+1) ≤
      Real.exp (1-a*t+k*a+mass*((1-t)^2+k^2)/2) *
        probePick ‖1+(mass:ℂ)*(t:ℂ)*(γ-((1-t:ℝ):ℂ))‖ (t/k)/((m:ℝ)+1) := by
  let mass := (m:ℝ)*a^2
  let x := a*(1-t)
  have ha0 := v.radius_pos
  have hmR : 0<(m:ℝ) := by exact_mod_cast (by omega : 0<m)
  have hx : 0≤x := mul_nonneg ha0.le (sub_nonneg.mpr ht1)
  have hxa : x≤a := by dsimp only [x]; nlinarith only [mul_nonneg ha0.le ht]
  have hr : 0<a*k := mul_pos ha0 hk
  have hkx : x+a*k≤6/25 := by dsimp only [x]; nlinarith only [hD]
  have hw := v.fock_signed_endpoint hm (by linarith) hx hxa hr hkx ((m:ℂ)*(a:ℂ)*γ)
  have hLin : (1:ℂ)+((x-a:ℝ):ℂ)*((m:ℂ)*(x:ℂ)-(m:ℂ)*(a:ℂ)*γ) =
      1+(mass:ℂ)*(t:ℂ)*(γ-((1-t:ℝ):ℂ)) := by dsimp only [x,mass]; push_cast; ring
  have hW : (a-x)/(a*k)=t/k := by dsimp only [x]; field_simp; ring
  rw [hLin,hW] at hw
  have hE : 1-a+x+a*k+(m:ℝ)*(x^2+(a*k)^2)/2 = 1-a*t+k*a+mass*((1-t)^2+k^2)/2 := by
    dsimp only [x,mass];ring
  rw [hE] at hw
  exact div_le_div_of_nonneg_right hw (by positivity)

/-- The unsigned marked Fock bound for the full physical derivative ratio. -/
theorem EndpointViolation.compact_ordinary_fock_product_denominator {m : ℕ} (hm : 148≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : a≤1) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {N : ℝ} (hN : 0<N) (hn : N≤‖(rootPoly z).derivative.eval (z i)‖)
    {t k : ℝ} (ht : 0≤t) (ht1 : t≤1) (hk : 0<k) (hD : a*(1-t+k)≤6/25) :
    let mass := (m:ℝ)*a^2
    ‖originProduct (reciprocalFamily a ζ) a t‖ ≤
      Real.exp (1-a*t+k*a+mass*((1-t)^2+k^2)/2)*
        probePick |1-mass*t*(1-t)| (t/k)/N := by
  let mass := (m:ℝ)*a^2
  let q := reciprocalFamily a ζ
  have hd := v.compact_ordinary_fock_scaled hm ha ht ht1 hk hD 0
  dsimp only at hd
  simp only [mul_zero,zero_mul,sub_zero,zero_sub,mul_neg,←sub_eq_add_neg] at hd
  have hh : (1:ℂ)-(mass:ℂ)*(t:ℂ)*((1-t:ℝ):ℂ)=((1-mass*t*(1-t):ℝ):ℂ) := by push_cast; ring
  change _ ≤ Real.exp _*probePick ‖(1:ℂ)-(mass:ℂ)*(t:ℂ)*((1-t:ℝ):ℂ)‖ (t/k)/((m:ℝ)+1) at hd
  rw [hh,Complex.norm_real,Real.norm_eq_abs] at hd
  have hder := congrArg norm (v.derivative_product_at_shift ζ hζ a t)
  rw [norm_mul,show a-a*t=a*(1-t) by ring] at hder
  have hpos : 0<(m:ℝ)+1 := by positivity
  rw [div_le_div_iff_of_pos_right hpos] at hd
  rw [le_div_iff₀ hN]
  apply le_trans _ hd
  nlinarith only [hder,mul_le_mul_of_nonneg_right hn (norm_nonneg (originProduct q a t))]
  
/-- The unsigned marked Fock bound for the full physical derivative ratio. -/
theorem EndpointViolation.compact_ordinary_fock_product {m : ℕ} (hm : 148≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : a≤1) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {t k : ℝ} (ht : 0≤t) (ht1 : t≤1) (hk : 0<k) (hD : a*(1-t+k)≤6/25) :
    let mass := (m:ℝ)*a^2
    ‖originProduct (reciprocalFamily a ζ) a t‖ ≤
      Real.exp (1-a*t+k*a+mass*((1-t)^2+k^2)/2)*
        probePick |1-mass*t*(1-t)| (t/k)/((m:ℝ)+1) := by
  have hmark : (m:ℝ)+1≤‖(rootPoly z).derivative.eval (z i)‖ := by
    rw [norm_derivative_eq_critical_product]
    have hh : 1≤((rootPoly z).derivative.roots.map (dist (z i))).prod := by
      apply Multiset.one_le_prod
      intro y hy
      obtain ⟨w,hw,rfl⟩ := Multiset.mem_map.mp hy
      exact (v.outside _ (Polynomial.isRoot_of_mem_roots hw)).le
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hh (show 0≤(m:ℝ)+1 by positivity)]
  exact v.compact_ordinary_fock_product_denominator hm ha ζ hζ (by positivity) hmark ht ht1 hk hD

end Borcea
