import Borcea.EndpointInnerStageOrdinary
import Borcea.EndpointInnerStageOrdinaryCover
import Borcea.EndpointInnerStageRows

namespace Borcea
open BorceaVariance InnerRatioGrid InnerSignedAnnulus

theorem EndpointViolation.inner_stage_ordinary_box {m ml mu : ℕ} (hm : 1000≤ml)
    (hmL : ml≤m) (hmU : m≤mu)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {r : ℝ} (hR : (mean (reciprocalFamily a ζ)).re=r*a*secondMoment (reciprocalFamily a ζ))
    (b : Row) (S : ℚ) (hb : b.radius.Contains a) (hr : b.ratio.Contains r)
    (hS : (S:ℝ)≤secondMoment (reciprocalFamily a ζ)) (hS0 : 0<(S:ℝ))
    (hlo : (1/10:ℝ)≤(b.radius.lo:ℝ)) (hA : (b.radius.hi:ℝ)≤4/25)
    (hxL : (b.mass.lo:ℝ)≤(ml:ℝ)*(b.radius.lo:ℝ)^2)
    (hxU : (mu:ℝ)*(b.radius.hi:ℝ)^2≤(b.mass.hi:ℝ))
    (cert : OrdinaryCovered b S (17/5) ml) : False := by
  have hml : (ml:ℝ)≤m := by exact_mod_cast hmL
  have hmu : (m:ℝ)≤mu := by exact_mod_cast hmU
  have h0 : 0≤(b.radius.lo:ℝ) := by linarith
  have hx : b.mass.Contains ((m:ℝ)*a^2) := ⟨hxL.trans
    (mul_le_mul hml (pow_le_pow_left₀ h0 hb.1 2) (sq_nonneg _) (Nat.cast_nonneg m)),
    (mul_le_mul hmu (pow_le_pow_left₀ v.radius_pos.le hb.2 2) (sq_nonneg _) (Nat.cast_nonneg mu)).trans hxU⟩
  have hmR : (1000:ℝ)≤m := by exact_mod_cast hm.trans hmL
  have hroot : 31≤Real.sqrt ((m:ℝ)+1) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith only [hmR])
  have he : Real.exp (17/5:ℝ)≤31 := by
    have h := FockArithmetic.expUp_sound (17/5) (by norm_num)
    have h' : FockArithmetic.expUp (17/5)≤31 := by decide +kernel
    exact (show Real.exp (17/5:ℝ)≤(FockArithmetic.expUp (17/5):ℝ) by simpa using h).trans (by exact_mod_cast h')
  let C := ‖(a:ℂ)*mean (reciprocalFamily a ζ)*jointProduct (fun j=>z (i.succAbove j)) (reciprocalFamily a ζ)‖
  have fl := High.stage_origin_floor (by omega) v ζ hζ (by norm_num) hroot he (le_refl C) (by linarith only [hb.2,hA])
  obtain ⟨d,c,eq,dx,dr,dm,dp,ok⟩ := cert _ _ hx hr
  exact ordinary_sound (by omega) v ζ hζ d c (hlo.trans hb.1) (eq ▸ hb) (eq ▸ hA) dr
    (by exact_mod_cast dp) dx (by exact_mod_cast dm) hS0 hS (by exact_mod_cast hmL)
    hR (by push_cast;exact fl.1) ok

end Borcea
