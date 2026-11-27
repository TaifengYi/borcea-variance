import Borcea.EndpointDirectProfile

namespace Borcea.EndpointProfile
open BorceaVariance MeasureTheory

def slope (g p t : ℚ) := (99/100)*max g (p-t/2)
def quadratic (p t : ℚ) := (99/100)*t*(p-t/2)
def phaseFloor (g p l u : ℚ) := max ((99/100)*l*g) (min (quadratic p l) (quadratic p u))

def panelPrice (Y g p l u : ℚ) : ℚ :=
  let v := 1/((27/10)*slope g p u)
  let c := phaseFloor g p l u
  if 1 ≤ Y*c then min v (Y*u/(1+Y*c/32)^32) else v

def integralPrice (Y g p : ℚ) : ℚ :=
  (∑ j ∈ Finset.range 32,
    (⌈1000*panelPrice Y g p ((j:ℚ)/32) (((j:ℚ)+1)/32)⌉ : ℚ))/32000

private theorem uniform_peak {Y t H : ℝ} (hY : 0 ≤ Y) (ht : 0 ≤ t) (hh : 0 < H) :
    Y*t*Real.exp (-(Y*t*H)) ≤ 1/((27/10)*H) := by
  have h := Real.add_one_le_exp (Y*t*H-1)
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at h
  have he := mul_le_mul_of_nonneg_left (show 27/10 ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9])
    (show 0≤Y*t*H by positivity)
  rw [Real.exp_neg,←div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  nlinarith only [h,he]

private theorem decreasing_peak {Y T c t u : ℝ} (hT : 0 < T) (hY : T ≤ Y)
    (hc : 1 ≤ T*c) (ht : 0 ≤ t) (hu : t ≤ u) :
    Y*t*Real.exp (-(Y*c)) ≤ T*u/(1+T*c/32)^32 := by
  have hc0 : 0 ≤ c := nonneg_of_mul_nonneg_right (by linarith : 0≤T*c) hT
  have h := Real.add_one_le_exp (c*(Y-T))
  have hy : Y ≤ T*Real.exp (c*(Y-T)) := by
    nlinarith only [mul_le_mul_of_nonneg_left h hT.le,mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hY)]
  have hp := pow_le_pow_left₀ (by positivity : 0≤1+T*c/32)
    (show 1+T*c/32 ≤ Real.exp (T*c/32) by linarith [Real.add_one_le_exp (T*c/32)]) 32
  rw [←Real.exp_nat_mul,show (32:ℕ)*(T*c/32)=T*c by push_cast; ring] at hp
  rw [Real.exp_neg,←div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  have hu0 := ht.trans hu
  have hmul := mul_le_mul (mul_le_mul hy hu ht (by positivity)) hp (by positivity) (by positivity)
  rw [show T*Real.exp (c*(Y-T))*u*Real.exp (T*c) =
    T*u*(Real.exp (T*c)*Real.exp (c*(Y-T))) by ring,←Real.exp_add,show T*c+c*(Y-T)=Y*c by ring] at hmul
  exact hmul

private theorem panel_le {T g p l u : ℚ} (hT : 0<T) (hg : 0<g) (hl : 0≤l)
    {Y t : ℝ} (hY : (T:ℝ)≤Y) (ht : t∈Set.Icc (l:ℝ) (u:ℝ)) :
    Y*t*Real.exp (-(Y*(99/100)*t*max (g:ℝ) ((p:ℝ)-t/2))) ≤ (panelPrice T g p l u : ℝ) := by
  let c := phaseFloor g p l u
  let f := (99/100:ℝ)*t*max (g:ℝ) ((p:ℝ)-t/2)
  have hYp : 0 < Y := (Rat.cast_pos.mpr hT).trans_le hY
  have ht0 : 0 ≤ t := (Rat.cast_nonneg.mpr hl).trans ht.1
  have hsg : 0 < (slope g p u:ℝ) := by
    simp only [slope,Rat.cast_mul,Rat.cast_max,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat]
    exact mul_pos (by norm_num) ((Rat.cast_pos.mpr hg).trans_le (le_max_left _ _))
  have hs : t*(slope g p u:ℝ) ≤ f := by
    dsimp only [f,slope]
    push_cast
    have hmax := max_le_max_left (g:ℝ) (show (p:ℝ)-(u:ℝ)/2 ≤ (p:ℝ)-t/2 by linarith [ht.2])
    nlinarith only [mul_le_mul_of_nonneg_left hmax ht0]
  have hcf : (c:ℝ) ≤ f := by
    dsimp only [c,phaseFloor,quadratic,f]
    push_cast
    apply max_le
    · have hu : 0 ≤ (g:ℝ) := (Rat.cast_pos.mpr hg).le
      nlinarith only [mul_le_mul ht.1 (le_max_left (g:ℝ) ((p:ℝ)-t/2)) hu ht0]
    · have hval := mul_le_mul_of_nonneg_left (le_max_right (g:ℝ) ((p:ℝ)-t/2)) ht0
      by_cases htt : t≤(p:ℝ)
      · apply (min_le_left _ _).trans
        nlinarith only [hval,mul_nonneg (sub_nonneg.mpr ht.1) (show 0≤2*(p:ℝ)-(l:ℝ)-t by linarith [ht.1])]
      · apply (min_le_right _ _).trans
        nlinarith only [hval,mul_nonneg (sub_nonneg.mpr ht.2) (show 0≤(u:ℝ)+t-2*(p:ℝ) by linarith [ht.2])]
  have monotone {v : ℝ} (hv : v ≤ f) :
      Y*t*Real.exp (-(Y*(99/100)*t*max (g:ℝ) ((p:ℝ)-t/2))) ≤ Y*t*Real.exp (-(Y*v)) := by
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (mul_nonneg hYp.le ht0)
    dsimp only [f] at hv
    nlinarith only [mul_le_mul_of_nonneg_left hv hYp.le]
  have hfirst := (monotone hs).trans (by
    simpa only [mul_assoc] using uniform_peak hYp.le ht0 hsg)
  dsimp only [panelPrice]
  split_ifs with hc
  · rw [Rat.cast_min]; apply le_min
    · push_cast; exact hfirst
    · have hp : 1≤(T:ℝ)*(c:ℝ) := by exact_mod_cast hc
      have h := (monotone hcf).trans (decreasing_peak (Rat.cast_pos.mpr hT) hY hp ht0 ht.2)
      push_cast; exact h
  · push_cast; exact hfirst

theorem integral_bound (T g p : ℚ) (hT : 0<T) (hg : 0<g) (Y : ℝ) (hY : (T:ℝ) ≤ Y) :
    (∫ t in (0:ℝ)..1, Y*t*Real.exp (-(Y*(99/100)*t*max (g:ℝ) ((p:ℝ)-t/2)))) ≤
      (integralPrice T g p : ℝ) := by
  let f := fun t : ℝ => Y*t*Real.exp (-(Y*(99/100)*t*max (g:ℝ) ((p:ℝ)-t/2)))
  let x := fun k : ℕ => (k:ℚ)/32
  let b := fun k : ℕ => ⌈1000*panelPrice T g p (x k) (x (k+1))⌉
  have hcont : Continuous f := by dsimp only [f]; fun_prop
  have hint (k : ℕ) : IntervalIntegrable f volume (x k:ℝ) (x (k+1):ℝ) := hcont.intervalIntegrable _ _
  have hseg (k : ℕ) : (∫ t in (x k:ℝ)..(x (k+1):ℝ), f t) ≤ (b k:ℝ)/32000 := by
    have he := intervalIntegral.integral_mono_on (show (x k:ℝ)≤(x (k+1):ℝ) by
      dsimp [x]; push_cast; linarith) (hint k) (intervalIntegrable_const (c:=(b k:ℝ)/1000)) (by
        intro t ht
        have h := panel_le (p:=p) hT hg (show 0≤x k by dsimp [x]; positivity) hY ht
        have hc : (1000:ℝ)*(panelPrice T g p (x k) (x (k+1)):ℝ) ≤ (b k:ℝ) := by
          exact_mod_cast Int.le_ceil (1000*panelPrice T g p (x k) (x (k+1)))
        change f t ≤ _
        dsimp only [f]
        linarith only [h,hc])
    rw [intervalIntegral.integral_const,smul_eq_mul] at he
    apply he.trans_eq
    dsimp only [x]; push_cast; ring
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (n:=32) fun k _ => hint k
  have hh := Finset.sum_le_sum (s:=Finset.range 32) fun k _ => hseg k
  rw [hsum] at hh
  norm_num [x] at hh
  apply hh.trans_eq
  simp only [integralPrice,b,x]
  push_cast
  simp only [Finset.sum_div]

end Borcea.EndpointProfile
