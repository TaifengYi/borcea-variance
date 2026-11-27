import Borcea.EndpointBridgeGaussianPrice
import Borcea.EndpointBridgeLogOuter

namespace Borcea
open BorceaVariance

theorem EndpointViolation.compact_ratio_middle_15000 {m : ℕ} (hm : 15000≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (ha6 : a≤6)
    (hlo : a*secondMoment (reciprocalFamily a ζ)/6≤(mean (reciprocalFamily a ζ)).re)
    (hhi : (mean (reciprocalFamily a ζ)).re≤(7/20)*a*secondMoment (reciprocalFamily a ζ))
    (hdev : a*secondMoment (reciprocalFamily a ζ)/4≤(∑j,|‖z j‖-1|)/((m:ℝ)+1)) : False := by
  by_cases big : 30000≤m
  · exact v.compact_ratio_middle_30000 big ζ hζ ha ha6 hlo hhi hdev
  by_cases ha2 : a≤1/5
  · exact v.inner_positive_drift_6000 (by omega) ha ha2 ζ hζ hlo
  have ha5 := le_of_not_ge ha2
  by_cases ha26 : a≤26/100
  · exact v.outer_log_15000 hm (by omega) ha5 (by linarith only [ha26]) ζ hζ hlo (Or.inl ha26)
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
  have hAS := (v.compact_outer_mass_floor (by omega) ha5 ha6 ζ hζ).1
  change 1/7≤a*s at hAS
  have geom (l A F Z S : ℝ) (hl : 0≤l) (hla : l≤a) (haA : a≤A) (hF0 : 0≤F)
      (hFlo : F≤1/7 ∨ (F*(1+l)^2≤l ∧ F*(2+l+A)≤1))
      (hZ0 : 0≤Z) (hZ : Z*(1+l)^2≤l^2) (hS0 : 0≤S) (hSu : S*(1+A)^2≤1) :
      F≤a*s ∧ Z≤a^2*s ∧ S≤s := by
    have hAp : 0≤A := hp.le.trans haA
    have hZt : l*(1+a)≤a*(1+l) := by linarith only [hla]
    have hza := pow_le_pow_left₀ (mul_nonneg hl (by positivity)) hZt 2
    have hzz := mul_le_mul_of_nonneg_left hZ (sq_nonneg (1+a))
    have hzt : Z*(1+a)^2≤a^2 := by
      apply (mul_le_mul_iff_left₀ (by positivity : 0<(1+l)^2)).mp
      nlinarith only [hzz,hza]
    have hss := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0≤1+a) (show 1+a≤1+A by linarith only [haA]) 2) hS0
    refine ⟨?_,?_,?_⟩
    · rcases hFlo with h | ⟨h1,h2⟩
      · exact h.trans hAS
      · have hΔ := mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hla)
        have hsq := mul_nonneg (sub_nonneg.mpr hla) (sub_nonneg.mpr haA)
        have hpoly : F*(1+a)^2≤a := by nlinarith only [h1,hΔ,mul_nonneg hF0 hsq]
        nlinarith only [mul_le_mul_of_nonneg_right hpoly hs0,mul_le_mul_of_nonneg_left hfloor hF0]
    · nlinarith only [mul_le_mul_of_nonneg_right hzt hs0,mul_le_mul_of_nonneg_left hfloor hZ0]
    · have hh : S*(1+a)^2≤1 := le_trans hss hSu
      nlinarith only [mul_le_mul_of_nonneg_right hh hs0,mul_le_mul_of_nonneg_left hfloor hS0]
  have cell {F Z S : ℚ} (hG : (F:ℝ)≤a*s ∧ (Z:ℝ)≤a^2*s ∧ (S:ℝ)≤s)
      (k U B K : ℚ) (hF : 0<(F:ℝ)) (hZ : 0≤(Z:ℝ)) (hS : 0<(S:ℝ))
      (hk : 0<(k:ℝ)) (hk1 : (k:ℝ)≤1/4) (hb : 0<(B:ℝ)) (hb1 : (B:ℝ)<1) (hkb : (k:ℝ)≤B)
      (hc : ((k:ℝ)≤1/5 ∧ (B:ℝ)≤4/5) ∨ a≤1)
      (hU : 0≤(U:ℝ)) (hgap : 2*(U:ℝ)<B) (hK : K=14 ∨ (K=5 ∧ a≤1/2))
      (hl : (k:ℝ)*a*s≤μ) (hu : μ≤(U:ℝ)*a*s) (hcheck : CompactGaussian.price 15000 F Z S k U B K<1) : False :=
    CompactGaussian.exclude hm v ζ hζ ha5 ha6 15000 F Z S k U B K (by norm_num)
      (by norm_num; exact hm) hF hG.1 hZ hG.2.1 hS hG.2.2 hk hk1 hb hb1 hkb hc hU hgap hK hl hu hdev hcheck
  change a*s/6≤μ at hlo
  change μ≤7/20*a*s at hhi
  have has0 := mul_nonneg hp.le hs0
  by_cases hA0 : a≤(30000/100000)
  · have hgeom := geom (26000/100000) (30000/100000) (16300/100000) (4250/100000) (59170/100000) (by norm_num) (by linarith only [ha26]) (by linarith only [hA0])
        (by norm_num) (Or.inr ⟨by norm_num,by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    by_cases hh0 : μ≤(18200/100000)*a*s
    · exact cell (F:=(16300/100000)) (Z:=(4250/100000)) (S:=(59170/100000)) (by push_cast; exact hgeom)
        (1/6) (18200/100000) (47000/100000) 5 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inr (by linarith only [hA0])) (by norm_num) (by norm_num)
        (Or.inr ⟨rfl,by linarith only [hA0]⟩)
        (by norm_num; nlinarith only [hlo,has0]) (by norm_num; nlinarith only [hh0]) (by decide +kernel)
    by_cases hh1 : μ≤(24700/100000)*a*s
    · exact cell (F:=(16300/100000)) (Z:=(4250/100000)) (S:=(59170/100000)) (by push_cast; exact hgeom)
        (18200/100000) (24700/100000) (58300/100000) 5 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inr (by linarith only [hA0])) (by norm_num) (by norm_num)
        (Or.inr ⟨rfl,by linarith only [hA0]⟩)
        (by norm_num; nlinarith only [le_of_not_ge hh0,has0]) (by norm_num; nlinarith only [hh1]) (by decide +kernel)
    by_cases hh2 : μ≤(34700/100000)*a*s
    · exact cell (F:=(16300/100000)) (Z:=(4250/100000)) (S:=(59170/100000)) (by push_cast; exact hgeom)
        (24700/100000) (34700/100000) (77200/100000) 5 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inr (by linarith only [hA0])) (by norm_num) (by norm_num)
        (Or.inr ⟨rfl,by linarith only [hA0]⟩)
        (by norm_num; nlinarith only [le_of_not_ge hh1,has0]) (by norm_num; nlinarith only [hh2]) (by decide +kernel)
    exact cell (F:=(16300/100000)) (Z:=(4250/100000)) (S:=(59170/100000)) (by push_cast; exact hgeom)
        (25000/100000) (35000/100000) (77800/100000) 5 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inr (by linarith only [hA0])) (by norm_num) (by norm_num)
        (Or.inr ⟨rfl,by linarith only [hA0]⟩)
        (by norm_num; nlinarith only [le_of_not_ge hh2,has0]) (by norm_num; nlinarith only [hhi]) (by decide +kernel)
  by_cases hA1 : a≤(50000/100000)
  · have hgeom := geom (30000/100000) (50000/100000) (17700/100000) (5325/100000) (4/9) (by norm_num) (by linarith only [hA0]) (by linarith only [hA1])
        (by norm_num) (Or.inr ⟨by norm_num,by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    by_cases hh0 : μ≤(24200/100000)*a*s
    · exact cell (F:=(17700/100000)) (Z:=(5325/100000)) (S:=(4/9)) (by push_cast; exact hgeom)
        (1/6) (24200/100000) (56100/100000) 5 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inr (by linarith only [hA1])) (by norm_num) (by norm_num)
        (Or.inr ⟨rfl,by linarith only [hA1]⟩)
        (by norm_num; nlinarith only [hlo,has0]) (by norm_num; nlinarith only [hh0]) (by decide +kernel)
    by_cases hh1 : μ≤(34700/100000)*a*s
    · exact cell (F:=(17700/100000)) (Z:=(5325/100000)) (S:=(4/9)) (by push_cast; exact hgeom)
        (24200/100000) (34700/100000) (76600/100000) 5 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inr (by linarith only [hA1])) (by norm_num) (by norm_num)
        (Or.inr ⟨rfl,by linarith only [hA1]⟩)
        (by norm_num; nlinarith only [le_of_not_ge hh0,has0]) (by norm_num; nlinarith only [hh1]) (by decide +kernel)
    exact cell (F:=(17700/100000)) (Z:=(5325/100000)) (S:=(4/9)) (by push_cast; exact hgeom)
        (25000/100000) (35000/100000) (77400/100000) 5 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inr (by linarith only [hA1])) (by norm_num) (by norm_num)
        (Or.inr ⟨rfl,by linarith only [hA1]⟩)
        (by norm_num; nlinarith only [le_of_not_ge hh1,has0]) (by norm_num; nlinarith only [hhi]) (by decide +kernel)
  by_cases hA2 : a≤1
  · have hgeom := geom (50000/100000) 1 (22000/100000) (1/9) (25000/100000) (by norm_num) (by linarith only [hA1]) (by linarith only [hA2])
        (by norm_num) (Or.inr ⟨by norm_num,by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    by_cases hh0 : μ≤(34700/100000)*a*s
    · exact cell (F:=(22000/100000)) (Z:=(1/9)) (S:=(25000/100000)) (by push_cast; exact hgeom)
        (1/6) (34700/100000) (77400/100000) 14 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inr (by linarith only [hA2])) (by norm_num) (by norm_num)
        (Or.inl rfl)
        (by norm_num; nlinarith only [hlo,has0]) (by norm_num; nlinarith only [hh0]) (by decide +kernel)
    exact cell (F:=(22000/100000)) (Z:=(1/9)) (S:=(25000/100000)) (by push_cast; exact hgeom)
        (25000/100000) (35000/100000) (82800/100000) 14 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inr (by linarith only [hA2])) (by norm_num) (by norm_num)
        (Or.inl rfl)
        (by norm_num; nlinarith only [le_of_not_ge hh0,has0]) (by norm_num; nlinarith only [hhi]) (by decide +kernel)
  have hgeom := geom 1 6 (1/7) (25000/100000) (1/49) (by norm_num) (by linarith only [hA2]) (by linarith only [ha6])
      (by norm_num) (Or.inl (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hh0 : μ≤(34700/100000)*a*s
  · exact cell (F:=(1/7)) (Z:=(25000/100000)) (S:=(1/49)) (by push_cast; exact hgeom)
      (1/6) (34700/100000) (76100/100000) 14 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inl ⟨by norm_num,by norm_num⟩) (by norm_num) (by norm_num)
      (Or.inl rfl)
      (by norm_num; nlinarith only [hlo,has0]) (by norm_num; nlinarith only [hh0]) (by decide +kernel)
  exact cell (F:=(1/7)) (Z:=(25000/100000)) (S:=(1/49)) (by push_cast; exact hgeom)
      (20000/100000) (35000/100000) (78700/100000) 14 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inl ⟨by norm_num,by norm_num⟩) (by norm_num) (by norm_num)
      (Or.inl rfl)
      (by norm_num; nlinarith only [le_of_not_ge hh0,has0]) (by norm_num; nlinarith only [hhi]) (by decide +kernel)

end Borcea
