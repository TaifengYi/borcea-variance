import Borcea.EndpointUnitGaussianScale
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace Borcea

/-- In normalized real coordinates, a point outside the sector of slope
one half forces a strict upper bound on the quadratic real part. -/
private theorem sector_double_angle {x y r : ℝ} (hx : 0≤x) (hy : 0≤y)
    (hxy : y≤x) (norm : x^2+y^2=1) (hr : 0≤r) (hu : r≤1)
    (bad : Real.sqrt (r/2)*Real.sqrt 5 < 2*y-x) :
    x^2-y^2 < (3*(1-r)-4*Real.sqrt (r*(2-r)))/5 := by
  let D := (2*y-x)/Real.sqrt 5
  let E := (2*x+y)/Real.sqrt 5
  have rt : 0<Real.sqrt 5 := by positivity
  have rt2 : Real.sqrt (5:ℝ)^2=5 := Real.sq_sqrt (by norm_num)
  have Dl : Real.sqrt (r/2)<D := (lt_div_iff₀ rt).mpr bad
  have D0 := (Real.sqrt_nonneg _).trans_lt Dl
  have E0 : 0≤E := by dsimp [E];positivity
  have d2 : D^2=(2*y-x)^2/5 := by dsimp [D];rw [div_pow,rt2]
  have e2 : E^2=(2*x+y)^2/5 := by dsimp [E];rw [div_pow,rt2]
  have de : D*E=(2*y-x)*(2*x+y)/5 := by dsimp [D,E];rw [div_mul_div_comm,←sq,rt2]
  have s1 : D^2+E^2=1 := by linarith only [d2,e2,norm]
  have dU : D≤E := by dsimp [D,E];apply div_le_div_of_nonneg_right _ rt.le;linarith
  have s2 := pow_le_pow_left₀ D0.le dU 2
  have hhalf : r/2<D^2 := by
    have H := mul_self_lt_mul_self (Real.sqrt_nonneg _) Dl
    nlinarith only [H,Real.sq_sqrt (show 0≤r/2 by linarith)]
  have pr : r*(2-r)≤(2*D*E)^2 := by
    have f := mul_nonneg (sub_nonneg.mpr hhalf.le) (show 0≤1-D^2-r/2 by linarith only [hhalf,s1,s2])
    nlinarith only [f,congrArg (fun q : ℝ=>q*D^2) s1]
  have root := (Real.sqrt_le_left (mul_nonneg (by positivity : 0≤2*D) E0)).mpr pr
  nlinarith only [de,d2,norm,hhalf,root]

/-- The archive's angular condition chooses a square root which places
the normalized linear parameter inside the unit half-Gaussian sector. -/
theorem endpoint_unit_sector_geometry (L c : ℂ) {r : ℝ}
    (hL : 0≤L.re) (hc : 0<c.re) (hn : ‖c‖≤1) (hr : 0≤r) (hr1 : r≤1)
    (harg : Real.sqrt (r/2)*‖L‖≤L.re)
    (hsector : (3*(1-r)-4*Real.sqrt (r*(2-r)))/5≤c.re) :
    ∃ w : ℂ,w^2=c ∧ 0<w.re ∧ ‖w‖≤1 ∧ -|(L/w).im|/2≤(L/w).re := by
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0<2)
  obtain ⟨w,hw,hre⟩ : ∃ w : ℂ,w^2=c ∧ 0≤w.re := by
    rcases le_total 0 v.re with h|h
    · exact ⟨v,hv,h⟩
    · exact ⟨-v,by simpa using hv,by simpa using h⟩
  have rc := congrArg Complex.re hw
  simp only [sq,Complex.mul_re] at rc
  have H := congrArg norm hw
  rw [norm_pow] at H
  have wn1 : ‖w‖≤1 := by nlinarith only [H,hn,sq_nonneg (‖w‖-1)]
  have wr : 0<w.re := by by_contra! h;nlinarith only [le_antisymm h hre,rc,hc,sq_nonneg w.im]
  have wne : w≠0 := by intro eq;rw [eq] at wr;simp at wr
  have wn := norm_pos_iff.mpr wne
  refine ⟨w,hw,wr,wn1,?_⟩
  let z := L/w
  have zl : w*z=L := by dsimp [z];field_simp
  by_contra! bad
  change z.re< -|z.im|/2 at bad
  have zne : z≠0 := by intro eq;rw [eq] at bad;norm_num at bad
  have zn := norm_pos_iff.mpr zne
  have root5 : 0<Real.sqrt 5 := by positivity
  have rt : Real.sqrt (5:ℝ)^2=5 := Real.sq_sqrt (by norm_num)
  have zsq : ‖z‖^2=z.re^2+z.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply];ring
  have hreal : z.re*Real.sqrt 5 < -‖z‖ := by
    have a : |z.im| < -2*z.re := by linarith only [bad]
    have sq' := mul_self_lt_mul_self (abs_nonneg _) a
    have pr : ‖z‖^2<(-z.re*Real.sqrt 5)^2 := by
      rw [mul_pow,rt];nlinarith only [sq',sq_abs z.im,zsq]
    have e := lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (by linarith only [a,abs_nonneg z.im]) root5.le) pr
    linarith only [e]
  have him : |z.im| *Real.sqrt 5≤2*‖z‖ := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (2:ℕ)≠0)).mp
    rw [mul_pow,rt,sq_abs,mul_pow]
    have sq' := mul_self_lt_mul_self (abs_nonneg z.im) (show |z.im| < -2*z.re by linarith only [bad])
    nlinarith only [sq',sq_abs z.im,zsq]
  let x := w.re/‖w‖
  let y := |w.im|/‖w‖
  have wx : x*‖w‖=w.re := div_mul_cancel₀ _ wn.ne'
  have wy : y*‖w‖=|w.im| := div_mul_cancel₀ _ wn.ne'
  have x0 : 0≤x := div_nonneg wr.le wn.le
  have y0 : 0≤y := div_nonneg (abs_nonneg _) wn.le
  have wsum : w.re^2+w.im^2=‖w‖^2 := by rw [Complex.sq_norm,Complex.normSq_apply];ring
  have xy : x^2+y^2=1 := by dsimp [x,y];rw [div_pow,div_pow,sq_abs,←add_div,wsum,div_self (pow_ne_zero _ wn.ne')]
  have yx : y≤x := by
    apply div_le_div_of_nonneg_right _ wn.le
    apply (pow_le_pow_iff_left₀ (abs_nonneg _) wr.le (by decide : (2:ℕ)≠0)).mp
    nlinarith only [sq_abs w.im,rc,hc]
  have drift : Real.sqrt (r/2)*Real.sqrt 5<2*y-x := by
    apply (mul_lt_mul_iff_left₀ (mul_pos wn zn)).mp
    have p := neg_abs_le (w.im*z.im)
    rw [abs_mul] at p
    have l := harg
    rw [←zl,norm_mul,Complex.mul_re] at l
    have R := mul_lt_mul_of_pos_left hreal wr
    have I := mul_le_mul_of_nonneg_left him (abs_nonneg w.im)
    nlinarith only [R,I,mul_le_mul_of_nonneg_right l root5.le,mul_le_mul_of_nonneg_right p root5.le,
      congrArg (fun a : ℝ=>a*‖z‖) wx,congrArg (fun a : ℝ=>a*‖z‖) wy]
  have impossible := sector_double_angle x0 y0 yx xy hr hr1 drift
  have ccmp : c.re≤x^2-y^2 := by
    have eq : c.re=(x^2-y^2)*‖w‖^2 := by
      nlinarith only [congrArg (fun v : ℝ=>v^2) wx,
        congrArg (fun v : ℝ=>v^2) wy,sq_abs w.im,rc]
    have pos : 0<x^2-y^2 := pos_of_mul_pos_left (eq ▸ hc) (sq_nonneg _)
    nlinarith only [eq,mul_le_mul_of_nonneg_left (H.trans_le hn) pos.le]
  exact (not_lt_of_ge (hsector.trans ccmp)) impossible

end Borcea

