import Borcea.EndpointFiniteGaussianTest
import Borcea.EndpointWideGaussianComplete
import Borcea.EndpointMiddlePrimitivePrice
import Borcea.EndpointHundredthCompactMoments
import Borcea.EndpointSmallMassSound

namespace Borcea
open BorceaVariance Set MeasureTheory

private theorem window_cubic_moment {c h : ℝ} (hc : 0<c) :
    (∫u in (0:ℝ)..h,u^3*Real.exp (-c*u^2))≤1/(2*c^2) := by
  let F (u : ℝ) := -(1+c*u^2)*Real.exp (-c*u^2)/(2*c^2)
  have hd (u : ℝ) : HasDerivAt F (u^3*Real.exp (-c*u^2)) u := by
    have h1 := ((((hasDerivAt_id u).pow 2).const_mul c).const_add 1).neg
    have h2 := (((hasDerivAt_id u).pow 2).const_mul (-c)).exp
    convert (h1.mul h2).div_const (2*c^2) using 1 <;> first | rfl | (dsimp [F]; field_simp; ring)
  have hcF : Continuous (fun u : ℝ => u^3*Real.exp (-c*u^2)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) (hcF.intervalIntegrable _ _)]
  dsimp [F]; norm_num only [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,Real.exp_zero,mul_one]
  have hp := mul_nonneg (show 0≤1+c*h^2 by positivity) (Real.exp_pos (-c*h^2)).le
  rw [sub_div',le_div_iff₀ (by positivity)]; field_simp; simp only [neg_mul] at hp; nlinarith
  positivity

theorem inner_window_error {W X C c r h F : ℝ} (hW : 0<W) (hr : 0≤r) (hh : 0<h) (hu : h<1)
    (hF : 0<F) (hC : c*W≤C) (hR : r*W≤X) (curv : F+h/(3*(1-h))≤c/2+r/h) :
    (∫u in (0:ℝ)..h,W*u^3/(3*(1-u))*Real.exp (-X*u-C*u^2/2+W*u^3/(3*(1-u))))≤
      1/(6*(1-h)*F^2*W) := by
  let S (u:ℝ) := W*u^3/(3*(1-u))
  let B := W/(3*(1-h))
  have hd0 : 0<3*(1-h) := by linarith
  have hS : ContinuousOn S (Icc 0 h) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop); intro t ht
    positivity [show 0<1-t by linarith only [ht.2,hu]]
  have hi : ContinuousOn (fun u=> S u*Real.exp (-X*u-C*u^2/2+S u)) (Icc 0 h) := by fun_prop
  have hc : Continuous (fun u:ℝ=>B*(u^3*Real.exp (-(F*W)*u^2))) := by fun_prop
  have H := intervalIntegral.integral_mono_on (μ:=volume) hh.le
    (hi.intervalIntegrable_of_Icc hh.le) (hc.intervalIntegrable 0 h) (fun u hu' => by
      have u0 := hu'.1
      have uh := hu'.2
      have du : 0<3*(1-u) := by linarith
      have su : S u≤B*u^3 := by
        dsimp [S,B]; rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_left (by positivity) hd0 (by linarith only [uh])
      have us : u/(3*(1-u))≤h/(3*(1-h)) := by
        rw [div_le_div_iff₀ du hd0]; nlinarith only [uh]
      have ss : S u=(W*u^2)*(u/(3*(1-u))) := by dsimp [S]; ring
      have lin : (r/h)*u^2≤r*u := by
        rw [div_mul_eq_mul_div,div_le_iff₀ hh]
        nlinarith only [mul_le_mul_of_nonneg_left uh (mul_nonneg hr u0)]
      have ex : -X*u-C*u^2/2+S u≤ -(F*W)*u^2 := by
        rw [ss]
        nlinarith only [mul_le_mul_of_nonneg_left us (mul_nonneg hW.le (sq_nonneg u)),
          mul_le_mul_of_nonneg_right curv (mul_nonneg hW.le (sq_nonneg u)),
          mul_le_mul_of_nonneg_left lin hW.le,mul_le_mul_of_nonneg_right hR u0,
          mul_le_mul_of_nonneg_right hC (sq_nonneg u)]
      exact (mul_le_mul su (Real.exp_le_exp.mpr ex) (Real.exp_pos _).le
        (mul_nonneg (div_nonneg hW.le hd0.le) (pow_nonneg u0 3))).trans_eq (by ring))
  apply H.trans
  rw [intervalIntegral.integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (window_cubic_moment (mul_pos hF hW)) (div_nonneg hW.le hd0.le)).trans_eq
  field_simp; ring

/-- Finite Gaussian window, using one lower mass in both tail exponents
and a normalized upper size for the primitive and cubic contributions. -/
theorem EndpointViolation.inner_low_window_exclusion {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {h c rl ru F E₁ E₂ φ d γ e p Z : ℝ} (hh : 0<h) (h1 : h<1) (ha : h≤a)
    (hz : 0<Z) (hc : 0≤c) (hr : 0≤rl) (hf : 0<F) (hφ : 0≤φ) (hd : 0<d) (hg : 0<γ)
    (hcurv : F+h/(3*(1-h))≤c/2+rl/h)
    (hφ' : 2*(1+h)*φ≤h^2-2*ru*h) (hd' : 2*(1+h)^2*d≤h^2+2*h-2*ru)
    (hγ : γ≤rl+h*c) (e₁ : Real.exp (-(Z*φ))≤E₁)
    (e₂ : Real.exp (-(Z*(rl*h+c*h^2/2)))≤E₂)
    (budget : p+e*(1/(6*(1-h)*F^2)+E₁/d+E₂/γ)<85/100)
    (hstats : let q := reciprocalFamily a ζ
      let W := ∑j,‖q j‖^2
      let X := (∑j,q j).re
      let C := (∑j,q j^2).re
      let V := Real.sqrt W+‖∑j,q j‖
      Z≤W ∧ rl*W≤X ∧ X≤ru*W ∧ c*W≤C ∧ V≤e*W ∧
      V/((m:ℝ)+1)*(a*Real.exp (1-a))≤p ∧ (∑j,(q j).im^2)≤23/100*W) : False := by
  let q := reciprocalFamily a ζ
  let W := ∑j,‖q j‖^2
  let X := (∑j,q j).re
  let C := (∑j,q j^2).re
  let V := Real.sqrt W+‖∑j,q j‖
  obtain ⟨hw,hrl,hru,hc',hv,hp,hj⟩ := hstats
  change Z≤W at hw
  change rl*W≤X at hrl
  change X≤ru*W at hru
  change c*W≤C at hc'
  change V≤e*W at hv
  have hw0 := hz.trans_le hw
  have hV : 0≤V := by dsimp only [V]; positivity
  let D := (W*h^2+2*W*h-2*X)/(2*(1+h)^2)
  have ds : d*W≤D := by
    dsimp only [D]; rw [le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hd' hw0.le,hru]
  have ds0 := (mul_pos hd hw0).trans_le ds
  have me := v.finite_window_scalar_test endpoint_wide_gaussian_sector (by omega) ζ hζ hh le_rfl h1 ha hj ds0
  change 85/100≤V/((m:ℝ)+1)*(a*Real.exp (1-a))+V*(_+_+_+_) at me
  rw [intervalIntegral.integral_same,add_zero] at me
  have ia := inner_window_error hw0 hr hh h1 hf hc' hrl hcurv
  have far : Z*φ ≤ (W*h^2-2*X*h)/(2*(1+h)) := by
    apply (mul_le_mul_of_nonneg_right hw hφ).trans
    rw [le_div_iff₀ (by positivity)]; nlinarith only [mul_le_mul_of_nonneg_right hφ' hw0.le,mul_le_mul_of_nonneg_right hru hh.le]
  have ex1 := (Real.exp_le_exp.mpr (neg_le_neg far)).trans e₁
  have small : Z*(rl*h+c*h^2/2)≤h*X+C*h^2/2 := by
    apply (mul_le_mul_of_nonneg_right hw (by positivity)).trans
    nlinarith only [mul_le_mul_of_nonneg_right hrl hh.le,mul_le_mul_of_nonneg_right hc' (sq_nonneg h)]
  have ex2 := (Real.exp_le_exp.mpr (neg_le_neg small)).trans e₂
  have dg : γ*W≤X+h*C := by
    nlinarith only [mul_le_mul_of_nonneg_right hγ hw0.le,mul_le_mul_of_nonneg_left hc' hh.le,hrl]
  have p1 := div_le_div₀ ((Real.exp_pos _).le.trans ex1) ex1 (mul_pos hd hw0) ds
  have p2 := div_le_div₀ ((Real.exp_pos _).le.trans ex2) ex2 (mul_pos hg hw0) dg
  rw [show -(h*X+C*h^2/2)= -h*X-C*h^2/2 by ring] at p2
  have all := add_le_add (add_le_add ia p1) p2
  have apos : 0<6*(1-h)*F^2 := by positivity [show 0<1-h by linarith]
  have nn : 0≤1/(6*(1-h)*F^2*W)+E₁/(d*W)+E₂/(γ*W) := by
    positivity [((Real.exp_pos _).le.trans e₁),((Real.exp_pos _).le.trans e₂)]
  have s := ((mul_le_mul_of_nonneg_left all hV).trans (mul_le_mul_of_nonneg_right hv nn)).trans_eq
    (show e*W*(1/(6*(1-h)*F^2*W)+E₁/(d*W)+E₂/(γ*W))=e*(1/(6*(1-h)*F^2)+E₁/d+E₂/γ) by field_simp)
  exact (not_lt_of_ge (me.trans (add_le_add hp s))) budget

end Borcea

