import Borcea.EndpointGaussianThreeQuarters
import Borcea.EndpointDirectFloor3000
import Borcea.EndpointInnerRatioPhysics
import Borcea.EndpointBridgeRatioFloors
import Borcea.EndpointBridgeGaussianPrice

namespace Borcea
open BorceaVariance

theorem EndpointViolation.outer_ratio_middle_3000 {m : ℕ} (hm : 3000≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/2≤a) (haut : a≤9/4)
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
  have hmR : (3000:ℝ)≤m := by exact_mod_cast hm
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
      (hl : (k:ℝ)*a*s≤μ) (hu : μ≤(U:ℝ)*a*s) (hcheck : CompactGaussian.price 3000 F Z S k U B K<99/100) : False := by
    have hY : 300≤a^2*((m:ℝ)*s) := by
      nlinarith only [mul_le_mul hmR (hZ.trans hG.2.1) (by norm_num) hmp.le]
    have hf := InnerRatioGrid.direct_floor_3000 hm v ζ hζ
      (v.middle_core_of_mass (by omega) ha6 ζ hζ hY)
    have he := CompactGaussian.integral_le_price_three_quarters (by omega : 2≤m) v ζ hζ ha5 ha6 3000 F Z S k U B K
      (by norm_num) (by norm_num; exact hm) hF hG.1 (by linarith only [hZ]) hG.2.1 hS hG.2.2
      hk hk1 hb hb1 hkb hc hU hgap hK hl hu
    have hr := (Rat.cast_lt (K:=ℝ)).mpr hcheck
    simp only [Rat.cast_div,Rat.cast_ofNat] at hr
    linarith only [he,hf,hr]
  by_cases hA0 : a≤(5300/10000)
  · have hg := small (5000/10000) (5300/10000) (8640/10000) (3732/10000) (1866/10000) (7464/10000) (by norm_num) (by linarith only [ha]) hA0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    by_cases split0 : μ≤(1720/10000)*a*s
    · exact cell (F:=(3732/10000)) (Z:=(1866/10000)) (S:=(7464/10000)) (by push_cast; exact hg)
          (1/6) (1720/10000) (4410/10000) 4 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inr ⟨rfl,by linarith only [hA0]⟩)
          (by norm_num; nlinarith only [hlo,has0]) (by norm_num; nlinarith only [split0,has0]) (by decide +kernel)
    by_cases split1 : μ≤(1990/10000)*a*s
    · exact cell (F:=(3732/10000)) (Z:=(1866/10000)) (S:=(7464/10000)) (by push_cast; exact hg)
          (1720/10000) (1990/10000) (4910/10000) 4 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inr ⟨rfl,by linarith only [hA0]⟩)
          (by norm_num; nlinarith only [le_of_not_ge split0,has0]) (by norm_num; nlinarith only [split1,has0]) (by decide +kernel)
    by_cases split2 : μ≤(2950/10000)*a*s
    · exact cell (F:=(3732/10000)) (Z:=(1866/10000)) (S:=(7464/10000)) (by push_cast; exact hg)
          (1990/10000) (2950/10000) (6630/10000) 4 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inr ⟨rfl,by linarith only [hA0]⟩)
          (by norm_num; nlinarith only [le_of_not_ge split1,has0]) (by norm_num; nlinarith only [split2,has0]) (by decide +kernel)
    exact cell (F:=(3732/10000)) (Z:=(1866/10000)) (S:=(7464/10000)) (by push_cast; exact hg)
        (2500/10000) (3500/10000) (7690/10000) 4 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inr ⟨rfl,by linarith only [hA0]⟩)
        (by norm_num; nlinarith only [le_of_not_ge split2,has0]) (by norm_num; nlinarith only [hhi,has0]) (by decide +kernel)
  by_cases hA1 : a≤(6100/10000)
  · have hg := small (5300/10000) (6100/10000) (8220/10000) (3580/10000) (1897/10000) (6756/10000) (by norm_num) (le_of_not_ge hA0) hA1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    by_cases split0 : μ≤(1690/10000)*a*s
    · exact cell (F:=(3580/10000)) (Z:=(1897/10000)) (S:=(6756/10000)) (by push_cast; exact hg)
          (1/6) (1690/10000) (4350/10000) 4 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inr ⟨rfl,by linarith only [hA1]⟩)
          (by norm_num; nlinarith only [hlo,has0]) (by norm_num; nlinarith only [split0,has0]) (by decide +kernel)
    by_cases split1 : μ≤(1810/10000)*a*s
    · exact cell (F:=(3580/10000)) (Z:=(1897/10000)) (S:=(6756/10000)) (by push_cast; exact hg)
          (1690/10000) (1810/10000) (4590/10000) 4 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inr ⟨rfl,by linarith only [hA1]⟩)
          (by norm_num; nlinarith only [le_of_not_ge split0,has0]) (by norm_num; nlinarith only [split1,has0]) (by decide +kernel)
    by_cases split2 : μ≤(2350/10000)*a*s
    · exact cell (F:=(3580/10000)) (Z:=(1897/10000)) (S:=(6756/10000)) (by push_cast; exact hg)
          (1810/10000) (2350/10000) (5510/10000) 4 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inr ⟨rfl,by linarith only [hA1]⟩)
          (by norm_num; nlinarith only [le_of_not_ge split1,has0]) (by norm_num; nlinarith only [split2,has0]) (by decide +kernel)
    exact cell (F:=(3580/10000)) (Z:=(1897/10000)) (S:=(6756/10000)) (by push_cast; exact hg)
        (2350/10000) (3500/10000) (7650/10000) 4 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inr ⟨rfl,by linarith only [hA1]⟩)
        (by norm_num; nlinarith only [le_of_not_ge split2,has0]) (by norm_num; nlinarith only [hhi,has0]) (by decide +kernel)
  by_cases hA2 : a≤(7500/10000)
  · have hg := small (6100/10000) (7500/10000) (7480/10000) (3412/10000) (2081/10000) (5595/10000) (by norm_num) (le_of_not_ge hA1) hA2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    by_cases split0 : μ≤(1860/10000)*a*s
    · exact cell (F:=(3412/10000)) (Z:=(2081/10000)) (S:=(5595/10000)) (by push_cast; exact hg)
          (1/6) (1860/10000) (4610/10000) 4 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inr ⟨rfl,by linarith only [hA2]⟩)
          (by norm_num; nlinarith only [hlo,has0]) (by norm_num; nlinarith only [split0,has0]) (by decide +kernel)
    by_cases split1 : μ≤(2670/10000)*a*s
    · exact cell (F:=(3412/10000)) (Z:=(2081/10000)) (S:=(5595/10000)) (by push_cast; exact hg)
          (1860/10000) (2670/10000) (6070/10000) 4 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inr ⟨rfl,by linarith only [hA2]⟩)
          (by norm_num; nlinarith only [le_of_not_ge split0,has0]) (by norm_num; nlinarith only [split1,has0]) (by decide +kernel)
    exact cell (F:=(3412/10000)) (Z:=(2081/10000)) (S:=(5595/10000)) (by push_cast; exact hg)
        (2500/10000) (3500/10000) (7650/10000) 4 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inr ⟨rfl,by linarith only [hA2]⟩)
        (by norm_num; nlinarith only [le_of_not_ge split1,has0]) (by norm_num; nlinarith only [hhi,has0]) (by decide +kernel)
  by_cases hA3 : a≤(8900/10000)
  · have hg := small (7500/10000) (8900/10000) (6780/10000) (3447/10000) (2585/10000) (4596/10000) (by norm_num) (le_of_not_ge hA2) hA3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    by_cases split0 : μ≤(1680/10000)*a*s
    · exact cell (F:=(3447/10000)) (Z:=(2585/10000)) (S:=(4596/10000)) (by push_cast; exact hg)
          (1/6) (1680/10000) (5410/10000) 14 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inl rfl)
          (by norm_num; nlinarith only [hlo,has0]) (by norm_num; nlinarith only [split0,has0]) (by decide +kernel)
    by_cases split1 : μ≤(1750/10000)*a*s
    · exact cell (F:=(3447/10000)) (Z:=(2585/10000)) (S:=(4596/10000)) (by push_cast; exact hg)
          (1680/10000) (1750/10000) (5510/10000) 14 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inl rfl)
          (by norm_num; nlinarith only [le_of_not_ge split0,has0]) (by norm_num; nlinarith only [split1,has0]) (by decide +kernel)
    by_cases split2 : μ≤(2050/10000)*a*s
    · exact cell (F:=(3447/10000)) (Z:=(2585/10000)) (S:=(4596/10000)) (by push_cast; exact hg)
          (1750/10000) (2050/10000) (5990/10000) 14 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inl rfl)
          (by norm_num; nlinarith only [le_of_not_ge split1,has0]) (by norm_num; nlinarith only [split2,has0]) (by decide +kernel)
    by_cases split3 : μ≤(2920/10000)*a*s
    · exact cell (F:=(3447/10000)) (Z:=(2585/10000)) (S:=(4596/10000)) (by push_cast; exact hg)
          (2050/10000) (2920/10000) (7370/10000) 14 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inl rfl)
          (by norm_num; nlinarith only [le_of_not_ge split2,has0]) (by norm_num; nlinarith only [split3,has0]) (by decide +kernel)
    exact cell (F:=(3447/10000)) (Z:=(2585/10000)) (S:=(4596/10000)) (by push_cast; exact hg)
        (2500/10000) (3500/10000) (8370/10000) 14 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inl rfl)
        (by norm_num; nlinarith only [le_of_not_ge split3,has0]) (by norm_num; nlinarith only [hhi,has0]) (by decide +kernel)
  by_cases hA4 : a≤1
  · have hg := small (8900/10000) 1 (6280/10000) (3509/10000) (3123/10000) (3943/10000) (by norm_num) (le_of_not_ge hA3) hA4
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    by_cases split0 : μ≤(2270/10000)*a*s
    · exact cell (F:=(3509/10000)) (Z:=(3123/10000)) (S:=(3943/10000)) (by push_cast; exact hg)
          (1/6) (2270/10000) (6110/10000) 14 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inl rfl)
          (by norm_num; nlinarith only [hlo,has0]) (by norm_num; nlinarith only [split0,has0]) (by decide +kernel)
    exact cell (F:=(3509/10000)) (Z:=(3123/10000)) (S:=(3943/10000)) (by push_cast; exact hg)
        (2270/10000) (3500/10000) (8210/10000) 14 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inl rfl)
        (by norm_num; nlinarith only [le_of_not_ge split0,has0]) (by norm_num; nlinarith only [hhi,has0]) (by decide +kernel)
  by_cases hA5 : a≤(12300/10000)
  · have hg := small 1 (12300/10000) (5400/10000) (2916/10000) (2916/10000) (2916/10000) (by norm_num) (le_of_not_ge hA4) hA5
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    by_cases split0 : μ≤(1720/10000)*a*s
    · exact cell (F:=(2916/10000)) (Z:=(2916/10000)) (S:=(2916/10000)) (by push_cast; exact hg)
          (1/6) (1720/10000) (5370/10000) 14 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inl rfl)
          (by norm_num; nlinarith only [hlo,has0]) (by norm_num; nlinarith only [split0,has0]) (by decide +kernel)
    by_cases split1 : μ≤(1980/10000)*a*s
    · exact cell (F:=(2916/10000)) (Z:=(2916/10000)) (S:=(2916/10000)) (by push_cast; exact hg)
          (1720/10000) (1980/10000) (5770/10000) 14 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inl rfl)
          (by norm_num; nlinarith only [le_of_not_ge split0,has0]) (by norm_num; nlinarith only [split1,has0]) (by decide +kernel)
    by_cases split2 : μ≤(2840/10000)*a*s
    · exact cell (F:=(2916/10000)) (Z:=(2916/10000)) (S:=(2916/10000)) (by push_cast; exact hg)
          (1980/10000) (2840/10000) (7170/10000) 14 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inl rfl)
          (by norm_num; nlinarith only [le_of_not_ge split1,has0]) (by norm_num; nlinarith only [split2,has0]) (by decide +kernel)
    exact cell (F:=(2916/10000)) (Z:=(2916/10000)) (S:=(2916/10000)) (by push_cast; exact hg)
        (2500/10000) (3500/10000) (8330/10000) 14 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inl rfl)
        (by norm_num; nlinarith only [le_of_not_ge split2,has0]) (by norm_num; nlinarith only [hhi,has0]) (by decide +kernel)
  by_cases hA6 : a≤(15000/10000)
  · have hg := small (12300/10000) (15000/10000) (4600/10000) (2602/10000) (3201/10000) (2116/10000) (by norm_num) (le_of_not_ge hA5) hA6
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    by_cases split0 : μ≤(1680/10000)*a*s
    · exact cell (F:=(2602/10000)) (Z:=(3201/10000)) (S:=(2116/10000)) (by push_cast; exact hg)
          (1/6) (1680/10000) (5290/10000) 14 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inl rfl)
          (by norm_num; nlinarith only [hlo,has0]) (by norm_num; nlinarith only [split0,has0]) (by decide +kernel)
    by_cases split1 : μ≤(1760/10000)*a*s
    · exact cell (F:=(2602/10000)) (Z:=(3201/10000)) (S:=(2116/10000)) (by push_cast; exact hg)
          (1680/10000) (1760/10000) (5410/10000) 14 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inl rfl)
          (by norm_num; nlinarith only [le_of_not_ge split0,has0]) (by norm_num; nlinarith only [split1,has0]) (by decide +kernel)
    by_cases split2 : μ≤(2170/10000)*a*s
    · exact cell (F:=(2602/10000)) (Z:=(3201/10000)) (S:=(2116/10000)) (by push_cast; exact hg)
          (1760/10000) (2170/10000) (6030/10000) 14 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inl rfl)
          (by norm_num; nlinarith only [le_of_not_ge split1,has0]) (by norm_num; nlinarith only [split2,has0]) (by decide +kernel)
    by_cases split3 : μ≤(3280/10000)*a*s
    · exact cell (F:=(2602/10000)) (Z:=(3201/10000)) (S:=(2116/10000)) (by push_cast; exact hg)
          (2170/10000) (3280/10000) (7810/10000) 14 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inl rfl)
          (by norm_num; nlinarith only [le_of_not_ge split2,has0]) (by norm_num; nlinarith only [split3,has0]) (by decide +kernel)
    exact cell (F:=(2602/10000)) (Z:=(3201/10000)) (S:=(2116/10000)) (by push_cast; exact hg)
        (2500/10000) (3500/10000) (8290/10000) 14 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inl rfl)
        (by norm_num; nlinarith only [le_of_not_ge split3,has0]) (by norm_num; nlinarith only [hhi,has0]) (by decide +kernel)
  by_cases hA7 : a≤(17600/10000)
  · have hg := small (15000/10000) (17600/10000) (4010/10000) (2412/10000) (3618/10000) (1608/10000) (by norm_num) (le_of_not_ge hA6) hA7
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    by_cases split0 : μ≤(1710/10000)*a*s
    · exact cell (F:=(2412/10000)) (Z:=(3618/10000)) (S:=(1608/10000)) (by push_cast; exact hg)
          (1/6) (1710/10000) (5310/10000) 14 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inl rfl)
          (by norm_num; nlinarith only [hlo,has0]) (by norm_num; nlinarith only [split0,has0]) (by decide +kernel)
    by_cases split1 : μ≤(2020/10000)*a*s
    · exact cell (F:=(2412/10000)) (Z:=(3618/10000)) (S:=(1608/10000)) (by push_cast; exact hg)
          (1710/10000) (2020/10000) (5730/10000) 14 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inl rfl)
          (by norm_num; nlinarith only [le_of_not_ge split0,has0]) (by norm_num; nlinarith only [split1,has0]) (by decide +kernel)
    by_cases split2 : μ≤(3120/10000)*a*s
    · exact cell (F:=(2412/10000)) (Z:=(3618/10000)) (S:=(1608/10000)) (by push_cast; exact hg)
          (2020/10000) (3120/10000) (7490/10000) 14 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inl rfl)
          (by norm_num; nlinarith only [le_of_not_ge split1,has0]) (by norm_num; nlinarith only [split2,has0]) (by decide +kernel)
    exact cell (F:=(2412/10000)) (Z:=(3618/10000)) (S:=(1608/10000)) (by push_cast; exact hg)
        (2500/10000) (3500/10000) (8250/10000) 14 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inl rfl)
        (by norm_num; nlinarith only [le_of_not_ge split2,has0]) (by norm_num; nlinarith only [hhi,has0]) (by decide +kernel)
  by_cases hA8 : a≤(19700/10000)
  · have hg := small (17600/10000) (19700/10000) (3630/10000) (2317/10000) (4079/10000) (1317/10000) (by norm_num) (le_of_not_ge hA7) hA8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    by_cases split0 : μ≤(1730/10000)*a*s
    · exact cell (F:=(2317/10000)) (Z:=(4079/10000)) (S:=(1317/10000)) (by push_cast; exact hg)
          (1/6) (1730/10000) (5310/10000) 14 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inl rfl)
          (by norm_num; nlinarith only [hlo,has0]) (by norm_num; nlinarith only [split0,has0]) (by decide +kernel)
    by_cases split1 : μ≤(2280/10000)*a*s
    · exact cell (F:=(2317/10000)) (Z:=(4079/10000)) (S:=(1317/10000)) (by push_cast; exact hg)
          (1730/10000) (2280/10000) (6090/10000) 14 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inl rfl)
          (by norm_num; nlinarith only [le_of_not_ge split0,has0]) (by norm_num; nlinarith only [split1,has0]) (by decide +kernel)
    exact cell (F:=(2317/10000)) (Z:=(4079/10000)) (S:=(1317/10000)) (by push_cast; exact hg)
        (2280/10000) (3500/10000) (8130/10000) 14 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inl rfl)
        (by norm_num; nlinarith only [le_of_not_ge split1,has0]) (by norm_num; nlinarith only [hhi,has0]) (by decide +kernel)
  by_cases hA9 : a≤(21200/10000)
  · have hg := small (19700/10000) (21200/10000) (3400/10000) (2277/10000) (4486/10000) (1156/10000) (by norm_num) (le_of_not_ge hA8) hA9
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    by_cases split0 : μ≤(1680/10000)*a*s
    · exact cell (F:=(2277/10000)) (Z:=(4486/10000)) (S:=(1156/10000)) (by push_cast; exact hg)
          (1/6) (1680/10000) (5250/10000) 14 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inl rfl)
          (by norm_num; nlinarith only [hlo,has0]) (by norm_num; nlinarith only [split0,has0]) (by decide +kernel)
    by_cases split1 : μ≤(1940/10000)*a*s
    · exact cell (F:=(2277/10000)) (Z:=(4486/10000)) (S:=(1156/10000)) (by push_cast; exact hg)
          (1680/10000) (1940/10000) (5570/10000) 14 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inl rfl)
          (by norm_num; nlinarith only [le_of_not_ge split0,has0]) (by norm_num; nlinarith only [split1,has0]) (by decide +kernel)
    by_cases split2 : μ≤(3230/10000)*a*s
    · exact cell (F:=(2277/10000)) (Z:=(4486/10000)) (S:=(1156/10000)) (by push_cast; exact hg)
          (1940/10000) (3230/10000) (7510/10000) 14 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inl rfl)
          (by norm_num; nlinarith only [le_of_not_ge split1,has0]) (by norm_num; nlinarith only [split2,has0]) (by decide +kernel)
    exact cell (F:=(2277/10000)) (Z:=(4486/10000)) (S:=(1156/10000)) (by push_cast; exact hg)
        (2500/10000) (3500/10000) (8250/10000) 14 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inl rfl)
        (by norm_num; nlinarith only [le_of_not_ge split2,has0]) (by norm_num; nlinarith only [hhi,has0]) (by decide +kernel)
  by_cases hA10 : a≤(22100/10000)
  · have hg := small (21200/10000) (22100/10000) (3280/10000) (2279/10000) (4831/10000) (1075/10000) (by norm_num) (le_of_not_ge hA9) hA10
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    by_cases split0 : μ≤(1960/10000)*a*s
    · exact cell (F:=(2279/10000)) (Z:=(4831/10000)) (S:=(1075/10000)) (by push_cast; exact hg)
          (1/6) (1960/10000) (5570/10000) 14 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inl rfl)
          (by norm_num; nlinarith only [hlo,has0]) (by norm_num; nlinarith only [split0,has0]) (by decide +kernel)
    by_cases split1 : μ≤(3390/10000)*a*s
    · exact cell (F:=(2279/10000)) (Z:=(4831/10000)) (S:=(1075/10000)) (by push_cast; exact hg)
          (1960/10000) (3390/10000) (7750/10000) 14 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inl rfl)
          (by norm_num; nlinarith only [le_of_not_ge split0,has0]) (by norm_num; nlinarith only [split1,has0]) (by decide +kernel)
    exact cell (F:=(2279/10000)) (Z:=(4831/10000)) (S:=(1075/10000)) (by push_cast; exact hg)
        (2500/10000) (3500/10000) (8250/10000) 14 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inl rfl)
        (by norm_num; nlinarith only [le_of_not_ge split1,has0]) (by norm_num; nlinarith only [hhi,has0]) (by decide +kernel)
  have hg := small (22100/10000) (22500/10000) (3230/10000) (2305/10000) (5094/10000) (1043/10000) (by norm_num) (le_of_not_ge hA10) (by linarith only [haut])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases split0 : μ≤(2340/10000)*a*s
  · exact cell (F:=(2305/10000)) (Z:=(5094/10000)) (S:=(1043/10000)) (by push_cast; exact hg)
        (1/6) (2340/10000) (6090/10000) 14 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inl rfl)
        (by norm_num; nlinarith only [hlo,has0]) (by norm_num; nlinarith only [split0,has0]) (by decide +kernel)
  exact cell (F:=(2305/10000)) (Z:=(5094/10000)) (S:=(1043/10000)) (by push_cast; exact hg)
      (2340/10000) (3500/10000) (8130/10000) 14 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inr (by linarith only [haut])) (by norm_num) (by norm_num) (Or.inl rfl)
      (by norm_num; nlinarith only [le_of_not_ge split0,has0]) (by norm_num; nlinarith only [hhi,has0]) (by decide +kernel)

end Borcea
