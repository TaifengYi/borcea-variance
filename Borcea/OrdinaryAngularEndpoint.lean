import Borcea.OrdinaryAngularSupport
import Borcea.OrdinaryRayChecker

namespace Borcea.FiniteExclusions.OrdinaryAngular

open FiniteCells OrdinaryRays Support

structure TraceProfile extends OrdinaryRays.Profile where
  ell : ℚ
  budget : ℚ
  others : ℕ

structure Endpoint where
  atLog : ℚ
  logCap : ℚ
  root : ℚ
  alpha : ℚ
  gamma : ℚ

def invSlope (j : ℕ) (c h l r : ℚ) : ℚ :=
  if j=1 then if 0≤c then -c/(l*r) else -c/h^2
  else if 0≤c then -c*(l+r)/(l^2*r^2) else -2*c/h^3

def invConst (j : ℕ) (c h l r : ℚ) : ℚ :=
  if j=1 then if 0≤c then c*(l+r)/(l*r) else 2*c/h
  else if 0≤c then c*(l^2+l*r+r^2)/(l^2*r^2) else 3*c/h^2

private theorem inverseLines {j : ℕ} (hj : j=1 ∨ j=2) (c h : ℚ) (I : Interval)
    {y : ℝ} (hl : 0<(I.lo:ℝ)) (hy : I.Contains y) (hh : 0<(h:ℝ)) :
    (c:ℝ)/y^j ≤ (invSlope j c h I.lo I.hi:ℝ)*y+(invConst j c h I.lo I.hi:ℝ) := by
  have hy' := hl.trans_le hy.1
  have hr := hy'.trans_le hy.2
  have hsec := mul_nonneg (sub_nonneg.mpr hy.1) (sub_nonneg.mpr hy.2)
  have htan := sq_nonneg ((h:ℝ)-y)
  rcases hj with rfl | rfl <;> by_cases hc : 0≤c
  · have hc' : (0:ℝ)≤c := by exact_mod_cast hc
    simp [invSlope,invConst,hc]
    field_simp
    nlinarith only [mul_nonneg hc' hsec]
  · have hc' : (c:ℝ)≤0 := by exact_mod_cast (le_of_not_ge hc)
    simp [invSlope,invConst,hc]
    field_simp
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg hc' htan]
  · have hc' : (0:ℝ)≤c := by exact_mod_cast hc
    simp [invSlope,invConst,hc]
    field_simp
    have hz : 0≤(I.lo:ℝ)*(I.hi:ℝ)+((I.lo:ℝ)+(I.hi:ℝ))*y := by positivity
    nlinarith only [mul_nonneg (mul_nonneg hc' hsec) hz]
  · have hc' : (c:ℝ)≤0 := by exact_mod_cast (le_of_not_ge hc)
    simp [invSlope,invConst,hc]
    field_simp
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg hc' (mul_nonneg htan
      (show 0≤(h:ℝ)+2*y by positivity))]

def endUpper (p : TraceProfile) (I : Interval) (v : ℚ) (t : Endpoint) : ℚ :=
  let E := (p.num:ℚ)/p.den
  let T := p.L*E*t.root^(p.num-p.den)
  let u := -p.k*v
  let w := p.ell*(1-2*v^2)
  let sa := p.d-T*t.alpha
  let sy := 1/t.atLog+invSlope 1 u t.atLog I.lo I.hi+invSlope 2 w t.atLog I.lo I.hi-
    p.d*v-T*(t.gamma-t.alpha*v)
  t.logCap-1+invConst 1 u t.atLog I.lo I.hi+invConst 2 w t.atLog I.lo I.hi+
    p.L*(E-1)*t.root^p.num+affineCap sa p.mark+affineCap sy I

def endpointOK (p : TraceProfile) (I : Interval) (v : ℚ) (t : Endpoint) : Bool :=
  decide (0<p.den ∧ p.den≤p.num ∧ p.num≤2*p.den ∧ 0≤p.L ∧
    0<I.lo ∧ 0<t.atLog ∧ 0<t.root ∧ 0≤p.mark.lo ∧ v^2≤1 ∧ t.alpha^2≤1 ∧
    t.gamma^2≤(1-t.alpha^2)*(1-v^2) ∧ logUpperOK t.atLog t.logCap)

theorem endpoint_sound (p : TraceProfile) (I : Interval) (v : ℚ) (t : Endpoint)
    {a y : ℝ} (ha : p.mark.Contains a) (hy : I.Contains y) (hOK : endpointOK p I v t) :
    score a y p.k p.d p.ell p.L ((p.num:ℝ)/p.den) v ≤ (endUpper p I v t:ℝ) := by
  obtain ⟨hd,hpd,_,hL,hl,hh,hr,hal,hv,hα,hγ,hlog⟩ := of_decide_eq_true hOK
  have hl' : (0:ℝ)<I.lo := by exact_mod_cast hl
  have hy' := hl'.trans_le hy.1
  have hh' : 0<(t.atLog:ℝ) := by exact_mod_cast hh
  have hL' : 0≤(p.L:ℝ) := by exact_mod_cast hL
  have ha' : 0≤a := (show (0:ℝ)≤p.mark.lo by exact_mod_cast hal).trans ha.1
  have hv' : (v:ℝ)^2≤1 := by exact_mod_cast hv
  have norm0 := radialSq_nonneg ha' hy'.le (show (v:ℝ)≤1 by nlinarith only [hv',sq_nonneg ((v:ℝ)-1)])
  have proj := radial_projection (a:=a) (y:=y) hv'
    (show (t.alpha:ℝ)^2≤1 by exact_mod_cast hα)
    (show (t.gamma:ℝ)^2≤(1-(t.alpha:ℝ)^2)*(1-(v:ℝ)^2) by exact_mod_cast hγ)
  let E := (p.num:ℝ)/(p.den:ℝ)
  have hs := signed_tangent hd hpd (show 0<(t.root:ℝ) by exact_mod_cast hr)
    (Real.sqrt (radialSq a y v)) 1 (by norm_num)
  rw [one_mul,abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_eq_rpow,← Real.rpow_mul norm0] at hs
  change E*(t.root:ℝ)^(p.num-p.den)*(radialSq a y v)^(1/2:ℝ)-
      (E-1)*(t.root:ℝ)^p.num ≤ (radialSq a y v)^(1/2*E) at hs
  rw [show 1/2*E=E/2 by ring,← Real.sqrt_eq_rpow] at hs
  have he : 0≤E := by dsimp [E]; positivity
  have hp := mul_le_mul_of_nonneg_left proj
    (mul_nonneg he (pow_nonneg (show 0≤(t.root:ℝ) by positivity) (p.num-p.den)))
  have hp' := mul_le_mul_of_nonneg_left ((sub_le_sub_right hp _).trans hs) hL'
  have hlog1 := logUpper_sound hlog hh' le_rfl
  have hlog2 := Real.log_le_sub_one_of_pos (div_pos hy' hh')
  rw [Real.log_div hy'.ne' hh'.ne'] at hlog2
  let u := -p.k*v
  let w := p.ell*(1-2*v^2)
  let T := p.L*((p.num:ℚ)/p.den)*t.root^(p.num-p.den)
  have inv1 := inverseLines (j:=1) (Or.inl rfl) u t.atLog I hl' hy hh'
  have inv2 := inverseLines (j:=2) (Or.inr rfl) w t.atLog I hl' hy hh'
  let sa := p.d-T*t.alpha
  let sy := 1/t.atLog+invSlope 1 u t.atLog I.lo I.hi+invSlope 2 w t.atLog I.lo I.hi-
    p.d*v-T*(t.gamma-t.alpha*v)
  have ac := affine_bound sa p.mark ha
  have yc := affine_bound sy I hy
  change _ ≤ (((t.logCap-1+invConst 1 u t.atLog I.lo I.hi+invConst 2 w t.atLog I.lo I.hi+
    p.L*((p.num:ℚ)/p.den-1)*t.root^p.num+affineCap sa p.mark+affineCap sy I):ℚ):ℝ)
  have uEq : (u:ℝ) = -(p.k:ℝ)*(v:ℝ) := by simp [u]
  have wEq : (w:ℝ) = (p.ell:ℝ)*(1-2*(v:ℝ)^2) := by simp [w]
  have aEq : (sa:ℝ)=(p.d:ℝ)-(p.L:ℝ)*E*(t.root:ℝ)^(p.num-p.den)*(t.alpha:ℝ) := by
    simp [sa,T,E]
  have yEq : (sy:ℝ)=1/(t.atLog:ℝ)+(invSlope 1 u t.atLog I.lo I.hi:ℝ)+
    (invSlope 2 w t.atLog I.lo I.hi:ℝ)-(p.d:ℝ)*(v:ℝ)-
    (p.L:ℝ)*E*(t.root:ℝ)^(p.num-p.den)*((t.gamma:ℝ)-(t.alpha:ℝ)*(v:ℝ)) := by simp [sy,T,E]
  rw [uEq,pow_one] at inv1
  rw [wEq] at inv2
  rw [aEq] at ac
  rw [yEq] at yc
  dsimp only [score]
  push_cast
  change _ ≤ _+_+_
  dsimp only [E] at *
  have hsum := add_le_add (add_le_add (add_le_add hlog1 hlog2) (add_le_add inv1 inv2))
    (add_le_add hp' (add_le_add ac yc))
  simp only [div_eq_mul_inv] at hsum ⊢
  linarith only [hsum]

end Borcea.FiniteExclusions.OrdinaryAngular
