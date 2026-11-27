import Borcea.EndpointBridgeSignedPrefixSound

namespace Borcea.InnerSignedAnnulus
open BorceaVariance MeasureTheory Set FiniteCells

/-- A row bounds the logarithmic phase by two quadratics on each
time panel and the signed coefficient by a positive quadratic. -/
structure PanelRow where
  ratio : Interval
  lowMass : ℚ
  highMass : ℚ
  radius : ℚ
  tilt : ℚ
  curvature : ℚ
  quartic : ℚ
  b0 : ℚ
  b1 : ℚ
  b2 : ℚ

def quad (r f t : ℚ) := r*t+f*t^2

def phasePanel (b : PanelRow) (l h : ℚ) :=
  let e := b.quartic*h^2
  let f := b.curvature-b.radius*max |l/3-1/4| |h/3-1/4|-e
  let g := -(1/2:ℚ)-b.radius*h/3-e
  let p (r) := min (quad r (f-b.tilt*r) l) (quad r (f-b.tilt*r) h)
  max 0 (max (min (p b.ratio.lo) (p b.ratio.hi))
    (min (quad b.ratio.lo g l) (quad b.ratio.lo g h)))

def node (N j : ℕ) : ℚ := j/N

def panelPrice (b : PanelRow) (l h : ℚ) :=
  let p := phasePanel b l h
  (⌈1000000*((h^2-l^2)/2*b.highMass*(b.b0+b.b1*h+b.b2*h^2)*
    SmallMassGrid.negExp (b.lowMass*p))⌉₊:ℚ)/1000000

def integralPrice (b : PanelRow) (N J : ℕ) :=
  ∑j∈Finset.range J,panelPrice b (node N j) (node N (j+1))

private theorem quad_endpoints {r f l t h : ℝ} (hr : 0≤r) (hl : 0≤l) (hlt : l≤t) (hth : t≤h) :
    min (r*l+f*l^2) (r*h+f*h^2) ≤ r*t+f*t^2 := by
  by_cases hf : 0≤f
  · exact (min_le_left ..).trans (add_le_add (mul_le_mul_of_nonneg_left hlt hr)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hlt 2) hf))
  by_cases hs : 0≤r+f*(t+l)
  · exact (min_le_left ..).trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr hlt) hs])
  · have ht : r+f*(t+h)≤0 := by
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hf)
        (sub_nonneg.mpr (hlt.trans hth)),le_of_not_ge hs]
    exact (min_le_right ..).trans (by nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hth) ht])

private theorem mix_endpoints {k c l x h : ℝ} (hl : l≤x) (hh : x≤h) :
    min (k*l+c) (k*h+c)≤k*x+c := by
  rcases le_total 0 k with h|h
  · exact (min_le_left ..).trans (add_le_add (mul_le_mul_of_nonneg_left hl h) le_rfl)
  · exact (min_le_right ..).trans (add_le_add (mul_le_mul_of_nonpos_left hh h) le_rfl)

theorem phase_panel_sound (b : PanelRow) {l h : ℚ} {t r : ℝ}
    (hlo : 0≤(l:ℝ)) (ht : (l:ℝ)≤t) (hT : t≤h) (hr : b.ratio.Contains r)
    (hr0 : 0≤(b.ratio.lo:ℝ)) (hA : 0≤(b.radius:ℝ)) (he : 0≤(b.quartic:ℝ)) :
    (phasePanel b l h:ℝ) ≤ max 0 (max
      (r*t*(1-(b.tilt:ℝ)*t)+((b.curvature:ℝ)-(b.radius:ℝ)*|t/3-1/4|)*t^2)
      (r*t-t^2/2-(b.radius:ℝ)*t^3/3)-(b.quartic:ℝ)*t^4) := by
  let E := (b.quartic:ℝ)*(h:ℝ)^2
  let A := (b.radius:ℝ)
  let L := max |(l:ℝ)/3-1/4| |(h:ℝ)/3-1/4|
  let f := (b.curvature:ℝ)-A*L-E
  let g := -(1/2:ℝ)-A*h/3-E
  have ht0 := hlo.trans ht
  have h₁ : |t/3-1/4|≤L := by
    apply abs_le.mpr
    constructor
    · have lo := (neg_abs_le ((l:ℝ)/3-1/4))
      dsimp only [L];linarith only [ht,lo,le_max_left |(l:ℝ)/3-1/4| |(h:ℝ)/3-1/4|]
    · have hi := le_abs_self ((h:ℝ)/3-1/4)
      dsimp only [L];linarith only [hT,hi,le_max_right |(l:ℝ)/3-1/4| |(h:ℝ)/3-1/4|]
  have h₂ : (b.quartic:ℝ)*t^4≤E*t^2 := by
    have H := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 hT 2) he
    nlinarith only [mul_le_mul_of_nonneg_right H (sq_nonneg t)]
  let p (x : ℝ) := min (x*(l:ℝ)+(f-(b.tilt:ℝ)*x)*(l:ℝ)^2)
    (x*(h:ℝ)+(f-(b.tilt:ℝ)*x)*(h:ℝ)^2)
  have hp (x : ℝ) (hx : 0≤x) : p x≤(t-(b.tilt:ℝ)*t^2)*x+f*t^2 := by
    refine (quad_endpoints (f:=f-(b.tilt:ℝ)*x) hx hlo ht hT).trans_eq ?_
    ring
  have hmix := mix_endpoints (k:=t-(b.tilt:ℝ)*t^2) (c:=f*t^2) hr.1 hr.2
  have hm := (min_le_min (hp _ hr0) (hp _ (hr0.trans (hr.1.trans hr.2)))).trans hmix
  have hq := quad_endpoints (f:=g) hr0 hlo ht hT
  have h₃ : min (p (b.ratio.lo:ℝ)) (p (b.ratio.hi:ℝ)) ≤
      r*t*(1-(b.tilt:ℝ)*t)+((b.curvature:ℝ)-A*|t/3-1/4|)*t^2-(b.quartic:ℝ)*t^4 := by
    dsimp only [f,E] at hm
    nlinarith only [hm,h₂,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hA) (sq_nonneg t)]
  have h₄ : min ((b.ratio.lo:ℝ)*(l:ℝ)+g*(l:ℝ)^2) ((b.ratio.lo:ℝ)*(h:ℝ)+g*(h:ℝ)^2) ≤
      r*t-t^2/2-A*t^3/3-(b.quartic:ℝ)*t^4 := by
    dsimp only [g,E] at hq
    nlinarith only [hq,h₂,mul_le_mul_of_nonneg_right hr.1 ht0,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT hA) (sq_nonneg t)]
  simp only [phasePanel,quad,Rat.cast_max,Rat.cast_min,Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat,
    Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_neg,Rat.cast_pow,Rat.cast_abs]
  rw [←max_sub_sub_right]
  exact max_le_max le_rfl (max_le_max h₃ h₄)

end Borcea.InnerSignedAnnulus
