import Borcea.EndpointBridgeCurve3500
import Borcea.EndpointGaussianThreeQuarters
import Borcea.EndpointDirectFloor3000
import Borcea.EndpointInnerRatioPhysics
import Borcea.EndpointBridgeRatioFloors
import Borcea.EndpointBridgeGaussianPrice

namespace Borcea
open BorceaVariance

theorem EndpointViolation.outer_ratio_middle_3500 {m : ℕ} (hm : 3500≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 38/100≤a) (haut : a≤1/2)
    (hlo : a*secondMoment (reciprocalFamily a ζ)/6≤(mean (reciprocalFamily a ζ)).re)
    (hhi : (mean (reciprocalFamily a ζ)).re≤(7/20)*a*secondMoment (reciprocalFamily a ζ)) : False := by
  have ha6 : a≤6 := by linarith only [haut]
  have ha5 : 1/5≤a := by linarith only [ha]
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let μ := (mean q).re
  have hp := v.radius_pos
  have hsf : 1/(1+a)^2≤s := by
    have h := v.floor; rw [←hζ,v.mark_eq] at h
    simpa [s,q,secondMoment,QuadraticTangZhang.secondMoment,reciprocalFamily,List.sum_ofFn,
      Function.comp_def,Complex.normSq_eq_norm_sq,dist_eq_norm,←inv_pow] using h
  have hs0 : 0≤s := QuadraticTangZhang.secondMoment_nonneg q
  have hfloor := (div_le_iff₀ (by positivity)).mp hsf
  have hmR : (3500:ℝ)≤m := by exact_mod_cast hm
  have hmp : 0<(m:ℝ) := by linarith only [hmR]
  change a*s/6≤μ at hlo
  change μ≤7/20*a*s at hhi
  have has0 := mul_nonneg hp.le hs0

  have small (l A t F Z S : ℝ) (hl : 0≤l) (hla : l≤a) (haA : a≤A)
      (ht : 0<t) (ht1 : t≤1) (hat : A*t≤1)
      (hc : 7/20*A^2*t^2 < (1-t)*(1-A*t))
      (hS : S≤t^2 ∨ S*(1+A)^2≤1) (hS0 : 0≤S)
      (hF : F≤l*S ∨ (1≤l ∧ F≤205/1000)) (hZ : Z≤l^2*S ∨ Z*(1+l)^2≤l^2) :
      F≤a*s ∧ Z≤a^2*s ∧ S≤s := by
    have hs : S≤s := by
      rcases hS with h | h
      · exact h.trans (v.ratio_second_moment_floor (by omega) ζ hζ haA
          (by norm_num : (0:ℝ)≤7/20) ht ht1 hat hc hhi)
      · apply le_trans _ hsf
        rw [le_div_iff₀ (by positivity)]
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith only [haA] : 1+a≤1+A) 2) hS0).trans h
    refine ⟨?_,?_,hs⟩
    · rcases hF with h | ⟨h₁,h₂⟩
      · exact h.trans (mul_le_mul hla hs hS0 hp.le)
      · exact h₂.trans (v.ratio_outer_mass_floor (by omega) ζ hζ (h₁.trans hla) ha6 hhi)
    · rcases hZ with h | h
      · exact h.trans (mul_le_mul (pow_le_pow_left₀ hl hla 2) hs hS0 (sq_nonneg _))
      · have hh := pow_le_pow_left₀ (by positivity : 0≤l*(1+a)) (show l*(1+a)≤a*(1+l) by linarith only [hla]) 2
        apply (mul_le_mul_iff_right₀ (by positivity : 0<(1+l)^2)).mp
        nlinarith only [h,mul_le_mul_of_nonneg_right hh hs0,mul_le_mul_of_nonneg_left hfloor (sq_nonneg l)]
  have cell {F Z S : ℚ} (hG : (F:ℝ)≤a*s ∧ (Z:ℝ)≤a^2*s ∧ (S:ℝ)≤s)
      (k U B K : ℚ) (hF : 0<(F:ℝ)) (hZ : 1/10≤(Z:ℝ)) (hS : 0<(S:ℝ))
      (hk : 0<(k:ℝ)) (hk1 : (k:ℝ)≤1/4) (hb : 0<(B:ℝ)) (hb1 : (B:ℝ)<1) (hkb : (k:ℝ)≤B)
      (hc : ((k:ℝ)≤1/5 ∧ (B:ℝ)≤4/5) ∨ a≤4)
      (hU : 0≤(U:ℝ)) (hgap : 2*(U:ℝ)<B) (hK : K=14 ∨ (K=4 ∧ a≤3/4))
      (hl : (k:ℝ)*a*s≤μ) (hu : μ≤(U:ℝ)*a*s) (hcheck : CompactGaussian.price 3500 F Z S k U B K<99/100) : False := by
    have hY : 300≤a^2*((m:ℝ)*s) := by
      nlinarith only [mul_le_mul hmR (hZ.trans hG.2.1) (by norm_num) hmp.le]
    have hf := InnerRatioGrid.direct_floor_3000 (by omega) v ζ hζ
      (v.middle_core_of_mass (by omega) ha6 ζ hζ hY)
    have he := CompactGaussian.integral_le_price_three_quarters (by omega : 2≤m) v ζ hζ ha5 ha6 3500 F Z S k U B K
      (by norm_num) (by norm_num; exact hm) hF hG.1 (by linarith only [hZ]) hG.2.1 hS hG.2.2
      hk hk1 hb hb1 hkb hc hU hgap hK hl hu
    have hr := (Rat.cast_lt (K:=ℝ)).mpr hcheck
    simp only [Rat.cast_div,Rat.cast_ofNat] at hr
    linarith only [he,hf,hr]
  by_cases hA0 : a≤(3900/10000)
  · have hg := small (3800/10000) (3900/10000) (9280/10000) (3272/10000) (1243/10000) (8611/10000) (by norm_num) (by linarith only [ha]) hA0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    by_cases low : μ≤21/100*a*s
    · exact v.outer_moderate_curved_3500 hm ha (by linarith only [hA0]) ζ hζ hlo low
    by_cases split0 : μ≤(2710/10000)*a*s
    · exact cell (F:=(3272/10000)) (Z:=(1243/10000)) (S:=(8611/10000)) (by push_cast; exact hg)
          (2100/10000) (2710/10000) (6310/10000) 4 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inr ⟨rfl,by linarith only [haut]⟩)
          (by norm_num; nlinarith only [le_of_not_ge low,has0]) (by norm_num; nlinarith only [split0,has0]) (by decide +kernel)
    exact cell (F:=(3272/10000)) (Z:=(1243/10000)) (S:=(8611/10000)) (by push_cast; exact hg)
        (2500/10000) (3500/10000) (7770/10000) 4 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inr ⟨rfl,by linarith only [haut]⟩)
        (by norm_num; nlinarith only [le_of_not_ge split0,has0]) (by norm_num; nlinarith only [hhi,has0]) (by decide +kernel)
  by_cases hA1 : a≤(4400/10000)
  · have hg := small (3900/10000) (4400/10000) (9070/10000) (3208/10000) (1251/10000) (8226/10000) (by norm_num) (le_of_not_ge hA0) hA1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    by_cases low : μ≤21/100*a*s
    · exact v.outer_moderate_curved_3500 hm ha (by linarith only [hA1]) ζ hζ hlo low
    by_cases split0 : μ≤(2700/10000)*a*s
    · exact cell (F:=(3208/10000)) (Z:=(1251/10000)) (S:=(8226/10000)) (by push_cast; exact hg)
          (2100/10000) (2700/10000) (6290/10000) 4 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inr ⟨rfl,by linarith only [haut]⟩)
          (by norm_num; nlinarith only [le_of_not_ge low,has0]) (by norm_num; nlinarith only [split0,has0]) (by decide +kernel)
    exact cell (F:=(3208/10000)) (Z:=(1251/10000)) (S:=(8226/10000)) (by push_cast; exact hg)
        (2500/10000) (3500/10000) (7730/10000) 4 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inr ⟨rfl,by linarith only [haut]⟩)
        (by norm_num; nlinarith only [le_of_not_ge split0,has0]) (by norm_num; nlinarith only [hhi,has0]) (by decide +kernel)
  by_cases hA2 : a≤(4500/10000)
  · have hg := small (4400/10000) (4500/10000) (9020/10000) (3579/10000) (1575/10000) (8136/10000) (by norm_num) (le_of_not_ge hA1) hA2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    by_cases low : μ≤21/100*a*s
    · exact v.outer_moderate_curved_3500 hm ha (by linarith only [hA2]) ζ hζ hlo low
    by_cases split0 : μ≤(3210/10000)*a*s
    · exact cell (F:=(3579/10000)) (Z:=(1575/10000)) (S:=(8136/10000)) (by push_cast; exact hg)
          (2100/10000) (3210/10000) (7110/10000) 4 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inr ⟨rfl,by linarith only [haut]⟩)
          (by norm_num; nlinarith only [le_of_not_ge low,has0]) (by norm_num; nlinarith only [split0,has0]) (by decide +kernel)
    exact cell (F:=(3579/10000)) (Z:=(1575/10000)) (S:=(8136/10000)) (by push_cast; exact hg)
        (2500/10000) (3500/10000) (7690/10000) 4 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inr ⟨rfl,by linarith only [haut]⟩)
        (by norm_num; nlinarith only [le_of_not_ge split0,has0]) (by norm_num; nlinarith only [hhi,has0]) (by decide +kernel)
  by_cases hA3 : a≤(4900/10000)
  · have hg := small (4500/10000) (4900/10000) (8840/10000) (3516/10000) (1582/10000) (7814/10000) (by norm_num) (le_of_not_ge hA2) hA3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    by_cases split0 : μ≤(1720/10000)*a*s
    · exact cell (F:=(3516/10000)) (Z:=(1582/10000)) (S:=(7814/10000)) (by push_cast; exact hg)
          (1/6) (1720/10000) (4450/10000) 4 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inr ⟨rfl,by linarith only [haut]⟩)
          (by norm_num; nlinarith only [hlo,has0]) (by norm_num; nlinarith only [split0,has0]) (by decide +kernel)
    by_cases split1 : μ≤(2000/10000)*a*s
    · exact cell (F:=(3516/10000)) (Z:=(1582/10000)) (S:=(7814/10000)) (by push_cast; exact hg)
          (1720/10000) (2000/10000) (4930/10000) 4 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inr ⟨rfl,by linarith only [haut]⟩)
          (by norm_num; nlinarith only [le_of_not_ge split0,has0]) (by norm_num; nlinarith only [split1,has0]) (by decide +kernel)
    by_cases split2 : μ≤(2970/10000)*a*s
    · exact cell (F:=(3516/10000)) (Z:=(1582/10000)) (S:=(7814/10000)) (by push_cast; exact hg)
          (2000/10000) (2970/10000) (6670/10000) 4 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inr ⟨rfl,by linarith only [haut]⟩)
          (by norm_num; nlinarith only [le_of_not_ge split1,has0]) (by norm_num; nlinarith only [split2,has0]) (by decide +kernel)
    exact cell (F:=(3516/10000)) (Z:=(1582/10000)) (S:=(7814/10000)) (by push_cast; exact hg)
        (2500/10000) (3500/10000) (7690/10000) 4 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inr ⟨rfl,by linarith only [haut]⟩)
        (by norm_num; nlinarith only [le_of_not_ge split2,has0]) (by norm_num; nlinarith only [hhi,has0]) (by decide +kernel)
  have hg := small (4900/10000) (5000/10000) (8790/10000) (3785/10000) (1855/10000) (7726/10000) (by norm_num) (le_of_not_ge hA3) (by linarith only [haut])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases split0 : μ≤(2280/10000)*a*s
  · exact cell (F:=(3785/10000)) (Z:=(1855/10000)) (S:=(7726/10000)) (by push_cast; exact hg)
        (1/6) (2280/10000) (5330/10000) 4 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inr ⟨rfl,by linarith only [haut]⟩)
        (by norm_num; nlinarith only [hlo,has0]) (by norm_num; nlinarith only [split0,has0]) (by decide +kernel)
  exact cell (F:=(3785/10000)) (Z:=(1855/10000)) (S:=(7726/10000)) (by push_cast; exact hg)
      (2280/10000) (3500/10000) (7610/10000) 4 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inr ⟨rfl,by linarith only [haut]⟩)
      (by norm_num; nlinarith only [le_of_not_ge split0,has0]) (by norm_num; nlinarith only [hhi,has0]) (by decide +kernel)

end Borcea
