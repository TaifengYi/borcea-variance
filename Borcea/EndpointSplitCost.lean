import Borcea.EndpointProfilePanels
import Borcea.ExteriorTailIntegral

namespace Borcea.EndpointProfile
open BorceaVariance MeasureTheory

def splitPrice (T g p x : ℚ) : ℚ :=
  let H := (99/100)*g
  let B := slope g p x
  1/(T*B^2) + (x/H+1/(T*H^2))/(1+T*H*x/32)^32

def analyticPrice (T g p : ℚ) : ℚ :=
  min (1/(T*((99/100)*g)^2))
    (min (splitPrice T g p (1/8)) (min (splitPrice T g p (1/4)) (splitPrice T g p (1/2))))

private theorem segmentCost {Y T H l u : ℝ} (hT : 0<T) (hY : T≤Y) (hH : 0<H)
    (hl : 0≤l) (hu : 0≤u) :
    (∫ t in l..u, Y*t*Real.exp (-(Y*H)*t)) ≤
      (l/H+1/(T*H^2))/(1+T*H*l/32)^32 := by
  have hy := hT.trans_le hY
  have hc : 0<Y*H := mul_pos hy hH
  have hint := mul_le_mul_of_nonneg_left (integral_linear_exp (h:=l) hu hc) hy.le
  have hI : (∫ t in l..u, Y*t*Real.exp (-(Y*H)*t)) =
      Y*(∫ t in l..u,t*Real.exp (-(Y*H)*t)) := by
    simp only [mul_assoc,intervalIntegral.integral_const_mul]
  rw [hI]
  rw [←mul_assoc,show Y*(l/(Y*H)+1/(Y*H)^2)=l/H+1/(Y*H^2) by field_simp] at hint
  apply hint.trans
  have hco := one_div_le_one_div_of_le (mul_pos hT (sq_pos_of_pos hH)) (mul_le_mul_of_nonneg_right hY (sq_nonneg H))
  have hp := pow_le_pow_left₀ (by positivity : 0≤1+T*H*l/32)
    (show 1+T*H*l/32 ≤ Real.exp (T*H*l/32) by linarith [Real.add_one_le_exp (T*H*l/32)]) 32
  rw [←Real.exp_nat_mul,show (32:ℕ)*(T*H*l/32)=T*H*l by push_cast; ring] at hp
  have hex := hp.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hY hH.le) hl))
  rw [show -(Y*H)*l = -(Y*H*l) by ring,Real.exp_neg,←div_eq_mul_inv]
  exact div_le_div₀ (by positivity) (by linarith) (by positivity) hex

private theorem analytic_segment (T g p : ℚ) {Y l u H : ℝ} (hT : 0<T) (hY : (T:ℝ) ≤ Y)
    (hH : 0<H) (hl : 0≤l) (hlu : l≤u)
    (hpoint : ∀ t∈Set.Icc l u, H ≤ (99/100)*max (g:ℝ) ((p:ℝ)-t/2)) :
    (∫ t in l..u,Y*t*Real.exp (-(Y*(99/100)*t*max (g:ℝ) ((p:ℝ)-t/2)))) ≤
      (l/H+1/((T:ℝ)*H^2))/(1+(T:ℝ)*H*l/32)^32 := by
  have hp := (Rat.cast_pos.mpr hT).trans_le hY
  have hh := intervalIntegral.integral_mono_on (μ:=volume) hlu
    (f:=fun t => Y*t*Real.exp (-(Y*(99/100)*t*max (g:ℝ) ((p:ℝ)-t/2))))
    (g:=fun t => Y*t*Real.exp (-(Y*H)*t))
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _) (by
      intro t ht
      have ht0 := hl.trans ht.1
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (mul_nonneg hp.le ht0)
      nlinarith only [mul_le_mul_of_nonneg_left (hpoint t ht) (mul_nonneg hp.le ht0)])
  exact hh.trans (segmentCost (Rat.cast_pos.mpr hT) hY hH hl (hl.trans hlu))

theorem analytic_bound (T g p : ℚ) (hT : 0<T) (hg : 0<g) (Y : ℝ) (hY : (T:ℝ) ≤ Y) :
    (∫ t in (0:ℝ)..1, Y*t*Real.exp (-(Y*(99/100)*t*max (g:ℝ) ((p:ℝ)-t/2)))) ≤
      (analyticPrice T g p : ℝ) := by
  let f := fun t : ℝ => Y*t*Real.exp (-(Y*(99/100)*t*max (g:ℝ) ((p:ℝ)-t/2)))
  let H := (99/100:ℝ)*(g:ℝ)
  have hg' : 0<(g:ℝ) := Rat.cast_pos.mpr hg
  have hH : 0<H := by dsimp [H]; positivity
  have hlo (t : ℝ) : H ≤ (99/100)*max (g:ℝ) ((p:ℝ)-t/2) :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
  have hfirst := analytic_segment T g p hT hY hH (by norm_num : (0:ℝ)≤0) (by norm_num : (0:ℝ)≤1) (fun t _ => hlo t)
  have hsplit {x : ℚ} (hx : 0≤x) (hx1 : x≤1) : (∫ t in (0:ℝ)..1,f t) ≤ (splitPrice T g p x:ℝ) := by
    let B := (slope g p x:ℝ)
    have hx' : (0:ℝ)≤x := by exact_mod_cast hx
    have hx1' : (x:ℝ)≤1 := by exact_mod_cast hx1
    have hb : ∀ t≤(x:ℝ), B ≤ (99/100)*max (g:ℝ) ((p:ℝ)-t/2) := by
      intro t ht
      dsimp [B,slope]; push_cast
      exact mul_le_mul_of_nonneg_left (max_le_max_left _ (by linarith)) (by norm_num)
    have hB : 0<B := by
      dsimp [B,slope]; push_cast
      exact mul_pos (by norm_num) (hg'.trans_le (le_max_left _ _))
    have h1 := analytic_segment T g p hT hY hB (by norm_num : (0:ℝ)≤0) hx' (fun t ht => hb t ht.2)
    have h2 := analytic_segment T g p hT hY hH hx' hx1' (fun t _ => hlo t)
    change (∫ t in (0:ℝ)..(x:ℝ),f t) ≤ _ at h1
    change (∫ t in (x:ℝ)..1,f t) ≤ _ at h2
    have hc : Continuous f := by dsimp [f]; fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (μ:=volume) 0 (x:ℝ)) (hc.intervalIntegrable _ 1)]
    apply (add_le_add h1 h2).trans_eq
    dsimp only [splitPrice,H,B]; push_cast; ring
  dsimp only [analyticPrice]; push_cast
  apply le_min
  · dsimp only [H] at hfirst; simpa using hfirst
  · exact le_min (hsplit (by norm_num : (0:ℚ)≤1/8) (by norm_num))
      (le_min (hsplit (by norm_num : (0:ℚ)≤1/4) (by norm_num)) (hsplit (by norm_num : (0:ℚ)≤1/2) (by norm_num)))

end Borcea.EndpointProfile
