import Borcea.EndpointBridgeFockTerminal

namespace Borcea.CompactFock
open BorceaVariance SmallMassGrid FiniteCells
open scoped ComplexConjugate

def radialExponent (A N M t r w : ℚ) :=
  2*M*((A*(1-t))^2+r^2)-N*w^2/8

def radialBox (l A t : ℚ) (D : QuarticEndpoint.I.CBox) :=
  QuarticEndpoint.I.csub
    (QuarticEndpoint.I.real ⟨4*l*(1-t),4*A*(1-t)⟩)
    (QuarticEndpoint.I.scale ⟨0,1⟩ D)

def radialCost (l A N M t r w : ℚ) (D : QuarticEndpoint.I.CBox) :=
  probeCost (radialExponent A N M t r w) (QuarticEndpoint.I.mag (radialBox l A t D)).hi (1/(N*r)) 1

theorem signed_radial_cost {m : ℕ} (hm : 0<m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (μ : ℂ) {l A N M t r w : ℚ} {D : QuarticEndpoint.I.CBox}
    (hℓ : (l:ℝ)≤a) (ha : a≤A) (hN : 0<(N:ℝ)) (hn : (N:ℝ)≤(m:ℝ)+1)
    (hM : (m:ℝ)+1≤M) (hD : D.Contains μ)
    (ht : 0≤(t:ℝ)) (ht1 : (t:ℝ)≤1) (hr : 0<(r:ℝ))
    (hwr : (A:ℝ)*(1-t)+r≤1/10) (hw : 0≤(w:ℝ))
    (hω : (w:ℝ)≤(∑j,|‖z j‖-1|)/((m:ℝ)+1)) (hE : radialExponent A N M t r w<256) :
    signedTerm z a μ t≤(radialCost l A N M t r w D:ℝ) := by
  let n := (m:ℝ)+1
  let x := a*(1-(t:ℝ))
  let frac := (m:ℝ)/n
  let C := ((4*x:ℝ):ℂ)-(frac:ℂ)*μ
  have hn0 : 0<n := by dsimp [n];positivity
  have hfrac : (⟨0,1⟩:Interval).Contains frac := by
    simp only [Interval.Contains,Rat.cast_zero,Rat.cast_one,frac]
    constructor
    · positivity
    · exact (div_le_one hn0).mpr (by dsimp [n];linarith)
  have hx : 0≤x := mul_nonneg v.radius_pos.le (sub_nonneg.mpr ht1)
  have hxa : x≤(A:ℝ)*(1-t) := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr ht1)
  have hxI : (⟨4*l*(1-t),4*A*(1-t)⟩:Interval).Contains (4*x) := by
    simp only [Interval.Contains,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_sub,Rat.cast_one]
    have he := mul_le_mul_of_nonneg_right hℓ (sub_nonneg.mpr ht1)
    dsimp [x] at *
    constructor <;> linarith only [he,hxa]
  have hbox : (radialBox l A t D).Contains C :=
    QuarticEndpoint.I.csub_mem (QuarticEndpoint.I.real_mem hxI) (QuarticEndpoint.I.scale_mem hfrac hD)
  have hlin := (QuarticEndpoint.I.mag_mem hbox).2
  have hnorm : ‖(x:ℂ)‖=x := by rw [Complex.norm_real,Real.norm_of_nonneg hx]
  have h := median_radial_gaussian_derivative (by omega : 0<m+1) z v.total v.median hw
    (by simpa only [Nat.cast_add,Nat.cast_one] using hω) (x:ℂ) (-(m:ℂ)*μ) 1 hr
    (by rw [hnorm];linarith only [hxa,hwr])
  simp only [one_mul,norm_one,hnorm,Complex.conj_ofReal,Nat.cast_add,Nat.cast_one] at h
  rw [show -(m:ℂ)*μ*(rootPoly z).eval (x:ℂ)+(rootPoly z).derivative.eval (x:ℂ)=
    (rootPoly z).derivative.eval (x:ℂ)-(m:ℂ)*μ*(rootPoly z).eval (x:ℂ) by ring] at h
  have hfr : (n:ℂ)*(frac:ℂ)=(m:ℂ) := by exact_mod_cast (show n*frac=(m:ℝ) by dsimp [frac];field_simp)
  have hC : -(m:ℂ)*μ+4*((m:ℂ)+1)*(x:ℂ)=(n:ℂ)*C := by
    dsimp only [C]; push_cast; rw [mul_sub,←mul_assoc (n:ℂ) (frac:ℂ),hfr]
    dsimp only [n];push_cast;ring
  rw [hC,norm_mul,Complex.norm_real,Real.norm_of_nonneg hn0.le,
    show 1/(r:ℝ)=n*(1/(n*(r:ℝ))) by field_simp,
    probePick_scale (norm_nonneg C) (by positivity) hn0.le] at h
  have hraw : signedTerm z a μ t≤Real.exp (n*(2*(x^2+(r:ℝ)^2)-(w:ℝ)^2/8))*
      probePick ‖C‖ (1/(n*(r:ℝ))) := by
    apply (div_le_iff₀ hn0).mpr
    exact h.trans_eq (by ring)
  have he : n*(2*(x^2+(r:ℝ)^2)-(w:ℝ)^2/8)≤(radialExponent A N M t r w:ℝ) := by
    simp only [radialExponent,Rat.cast_add,Rat.cast_one,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat]
    have hu := mul_le_mul hM (add_le_add_left (pow_le_pow_left₀ hx hxa 2) ((r:ℝ)^2))
      (by positivity : 0≤x^2+(r:ℝ)^2) (hn0.le.trans hM)
    have hl := mul_le_mul_of_nonneg_right hn (sq_nonneg (w:ℝ))
    change n*(x^2+(r:ℝ)^2)≤_ at hu
    change _≤n*(w:ℝ)^2 at hl
    linarith only [hu,hl]
  have hW : 1/(n*(r:ℝ))≤((1/(N*r):ℚ):ℝ) := by
    push_cast
    exact one_div_le_one_div_of_le (mul_pos hN hr) (mul_le_mul_of_nonneg_right hn hr.le)
  have hcost := probe_cost_bound (n:=1) (N:=1) hE he (norm_nonneg C) hlin (by positivity) hW
    (by norm_num) (by norm_num)
  exact hraw.trans (by simpa only [radialCost,div_one] using hcost)

end Borcea.CompactFock
