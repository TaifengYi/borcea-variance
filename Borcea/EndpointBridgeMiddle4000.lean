import Borcea.EndpointBridgeCurve4000
import Borcea.EndpointInnerRatioPhysics
import Borcea.EndpointBridgeRatioFloors
import Borcea.EndpointBridgeGaussianPrice

namespace Borcea
open BorceaVariance

theorem EndpointViolation.outer_ratio_middle_4000 {m : ℕ} (hm : 4000≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 38/100≤a) (ha6 : a≤6)
    (hlo : a*secondMoment (reciprocalFamily a ζ)/6≤(mean (reciprocalFamily a ζ)).re)
    (hhi : (mean (reciprocalFamily a ζ)).re≤(7/20)*a*secondMoment (reciprocalFamily a ζ)) : False := by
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
  have hmR : (4000:ℝ)≤m := by exact_mod_cast hm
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
      (k U B K : ℚ) (hF : 0<(F:ℝ)) (hZ : 3/40≤(Z:ℝ)) (hS : 0<(S:ℝ))
      (hk : 0<(k:ℝ)) (hk1 : (k:ℝ)≤1/4) (hb : 0<(B:ℝ)) (hb1 : (B:ℝ)<1) (hkb : (k:ℝ)≤B)
      (hc : ((k:ℝ)≤1/5 ∧ (B:ℝ)≤4/5) ∨ a≤1)
      (hU : 0≤(U:ℝ)) (hgap : 2*(U:ℝ)<B) (hK : K=14 ∨ (K=5 ∧ a≤1/2))
      (hl : (k:ℝ)*a*s≤μ) (hu : μ≤(U:ℝ)*a*s) (hcheck : CompactGaussian.price 4000 F Z S k U B K<1) : False := by
    have hY : 300≤a^2*((m:ℝ)*s) := by
      nlinarith only [mul_le_mul hmR (hZ.trans hG.2.1) (by norm_num) hmp.le]
    have hf := InnerRatioGrid.direct_floor hm v ζ hζ
      (v.middle_core_of_mass (by omega) ha6 ζ hζ hY)
    have he := CompactGaussian.integral_le_price (by omega : 2≤m) v ζ hζ ha5 ha6 4000 F Z S k U B K
      (by norm_num) (by norm_num; exact hm) hF hG.1 (by linarith only [hZ]) hG.2.1 hS hG.2.2
      hk hk1 hb hb1 hkb hc hU hgap hK hl hu
    have hr := (Rat.cast_lt (K:=ℝ)).mpr hcheck
    simp only [Rat.cast_one] at hr
    linarith only [he,hf,hr]
  by_cases hA0 : a≤(4500/10000)
  · have hg := small (3800/10000) (4500/10000) (9020/10000) (3091/10000) (1174/10000) (8136/10000) (by norm_num) (by linarith only [ha]) hA0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    by_cases low : μ≤21/100*a*s
    · exact v.outer_moderate_curved_4000 hm ha (by linarith only [hA0]) ζ hζ hlo low
    by_cases split0 : μ≤(2770/10000)*a*s
    · exact cell (F:=(3091/10000)) (Z:=(1174/10000)) (S:=(8136/10000)) (by push_cast; exact hg)
          (2100/10000) (2770/10000) (6550/10000) 5 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inr (by linarith only [hA0])) (by norm_num) (by norm_num)
          (Or.inr ⟨rfl,by linarith only [hA0]⟩)
          (by norm_num; nlinarith only [le_of_not_ge low,has0]) (by norm_num; nlinarith only [split0,has0]) (by decide +kernel)
    exact cell (F:=(3091/10000)) (Z:=(1174/10000)) (S:=(8136/10000)) (by push_cast; exact hg)
        (2500/10000) (3500/10000) (7850/10000) 5 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inr (by linarith only [hA0])) (by norm_num) (by norm_num)
        (Or.inr ⟨rfl,by linarith only [hA0]⟩)
        (by norm_num; nlinarith only [le_of_not_ge split0,has0]) (by norm_num; nlinarith only [hhi,has0]) (by decide +kernel)
  by_cases hA1 : a≤(5000/10000)
  · have hg := small (4500/10000) (5000/10000) (8790/10000) (3476/10000) (1564/10000) (7726/10000) (by norm_num) (le_of_not_ge hA0) hA1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    by_cases split0 : μ≤(2060/10000)*a*s
    · exact cell (F:=(3476/10000)) (Z:=(1564/10000)) (S:=(7726/10000)) (by push_cast; exact hg)
          (1/6) (2060/10000) (5090/10000) 5 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inr (by linarith only [hA1])) (by norm_num) (by norm_num)
          (Or.inr ⟨rfl,by linarith only [hA1]⟩)
          (by norm_num; nlinarith only [hlo,has0]) (by norm_num; nlinarith only [split0,has0]) (by decide +kernel)
    by_cases split1 : μ≤(3270/10000)*a*s
    · exact cell (F:=(3476/10000)) (Z:=(1564/10000)) (S:=(7726/10000)) (by push_cast; exact hg)
          (2060/10000) (3270/10000) (7270/10000) 5 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inr (by linarith only [hA1])) (by norm_num) (by norm_num)
          (Or.inr ⟨rfl,by linarith only [hA1]⟩)
          (by norm_num; nlinarith only [le_of_not_ge split0,has0]) (by norm_num; nlinarith only [split1,has0]) (by decide +kernel)
    exact cell (F:=(3476/10000)) (Z:=(1564/10000)) (S:=(7726/10000)) (by push_cast; exact hg)
        (2500/10000) (3500/10000) (7810/10000) 5 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inr (by linarith only [hA1])) (by norm_num) (by norm_num)
        (Or.inr ⟨rfl,by linarith only [hA1]⟩)
        (by norm_num; nlinarith only [le_of_not_ge split1,has0]) (by norm_num; nlinarith only [hhi,has0]) (by decide +kernel)
  by_cases hA2 : a≤(5700/10000)
  · have hg := small (5000/10000) (5700/10000) (8430/10000) (3553/10000) (1776/10000) (7106/10000) (by norm_num) (le_of_not_ge hA1) hA2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    by_cases split0 : μ≤(1710/10000)*a*s
    · exact cell (F:=(3553/10000)) (Z:=(1776/10000)) (S:=(7106/10000)) (by push_cast; exact hg)
          (1/6) (1710/10000) (5550/10000) 14 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inr (by linarith only [hA2])) (by norm_num) (by norm_num)
          (Or.inl rfl)
          (by norm_num; nlinarith only [hlo,has0]) (by norm_num; nlinarith only [split0,has0]) (by decide +kernel)
    by_cases split1 : μ≤(1900/10000)*a*s
    · exact cell (F:=(3553/10000)) (Z:=(1776/10000)) (S:=(7106/10000)) (by push_cast; exact hg)
          (1710/10000) (1900/10000) (5810/10000) 14 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inr (by linarith only [hA2])) (by norm_num) (by norm_num)
          (Or.inl rfl)
          (by norm_num; nlinarith only [le_of_not_ge split0,has0]) (by norm_num; nlinarith only [split1,has0]) (by decide +kernel)
    by_cases split2 : μ≤(2550/10000)*a*s
    · exact cell (F:=(3553/10000)) (Z:=(1776/10000)) (S:=(7106/10000)) (by push_cast; exact hg)
          (1900/10000) (2550/10000) (6870/10000) 14 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inr (by linarith only [hA2])) (by norm_num) (by norm_num)
          (Or.inl rfl)
          (by norm_num; nlinarith only [le_of_not_ge split1,has0]) (by norm_num; nlinarith only [split2,has0]) (by decide +kernel)
    exact cell (F:=(3553/10000)) (Z:=(1776/10000)) (S:=(7106/10000)) (by push_cast; exact hg)
        (2500/10000) (3500/10000) (8450/10000) 14 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inr (by linarith only [hA2])) (by norm_num) (by norm_num)
        (Or.inl rfl)
        (by norm_num; nlinarith only [le_of_not_ge split2,has0]) (by norm_num; nlinarith only [hhi,has0]) (by decide +kernel)
  by_cases hA3 : a≤(7300/10000)
  · have hg := small (5700/10000) (7300/10000) (7590/10000) (3283/10000) (1871/10000) (5760/10000) (by norm_num) (le_of_not_ge hA2) hA3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    by_cases split0 : μ≤(1740/10000)*a*s
    · exact cell (F:=(3283/10000)) (Z:=(1871/10000)) (S:=(5760/10000)) (by push_cast; exact hg)
          (1/6) (1740/10000) (5530/10000) 14 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inr (by linarith only [hA3])) (by norm_num) (by norm_num)
          (Or.inl rfl)
          (by norm_num; nlinarith only [hlo,has0]) (by norm_num; nlinarith only [split0,has0]) (by decide +kernel)
    by_cases split1 : μ≤(2060/10000)*a*s
    · exact cell (F:=(3283/10000)) (Z:=(1871/10000)) (S:=(5760/10000)) (by push_cast; exact hg)
          (1740/10000) (2060/10000) (6010/10000) 14 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inr (by linarith only [hA3])) (by norm_num) (by norm_num)
          (Or.inl rfl)
          (by norm_num; nlinarith only [le_of_not_ge split0,has0]) (by norm_num; nlinarith only [split1,has0]) (by decide +kernel)
    by_cases split2 : μ≤(2950/10000)*a*s
    · exact cell (F:=(3283/10000)) (Z:=(1871/10000)) (S:=(5760/10000)) (by push_cast; exact hg)
          (2060/10000) (2950/10000) (7470/10000) 14 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inr (by linarith only [hA3])) (by norm_num) (by norm_num)
          (Or.inl rfl)
          (by norm_num; nlinarith only [le_of_not_ge split1,has0]) (by norm_num; nlinarith only [split2,has0]) (by decide +kernel)
    exact cell (F:=(3283/10000)) (Z:=(1871/10000)) (S:=(5760/10000)) (by push_cast; exact hg)
        (2500/10000) (3500/10000) (8410/10000) 14 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inr (by linarith only [hA3])) (by norm_num) (by norm_num)
        (Or.inl rfl)
        (by norm_num; nlinarith only [le_of_not_ge split2,has0]) (by norm_num; nlinarith only [hhi,has0]) (by decide +kernel)
  by_cases hA4 : a≤1
  · have hg := small (7300/10000) 1 (6280/10000) (2878/10000) (2101/10000) (3943/10000) (by norm_num) (le_of_not_ge hA3) hA4
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    by_cases split0 : μ≤(1870/10000)*a*s
    · exact cell (F:=(2878/10000)) (Z:=(2101/10000)) (S:=(3943/10000)) (by push_cast; exact hg)
          (1/6) (1870/10000) (5630/10000) 14 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inr (by linarith only [hA4])) (by norm_num) (by norm_num)
          (Or.inl rfl)
          (by norm_num; nlinarith only [hlo,has0]) (by norm_num; nlinarith only [split0,has0]) (by decide +kernel)
    by_cases split1 : μ≤(2610/10000)*a*s
    · exact cell (F:=(2878/10000)) (Z:=(2101/10000)) (S:=(3943/10000)) (by push_cast; exact hg)
          (1870/10000) (2610/10000) (6790/10000) 14 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inr (by linarith only [hA4])) (by norm_num) (by norm_num)
          (Or.inl rfl)
          (by norm_num; nlinarith only [le_of_not_ge split0,has0]) (by norm_num; nlinarith only [split1,has0]) (by decide +kernel)
    exact cell (F:=(2878/10000)) (Z:=(2101/10000)) (S:=(3943/10000)) (by push_cast; exact hg)
        (2500/10000) (3500/10000) (8370/10000) 14 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inr (by linarith only [hA4])) (by norm_num) (by norm_num)
        (Or.inl rfl)
        (by norm_num; nlinarith only [le_of_not_ge split1,has0]) (by norm_num; nlinarith only [hhi,has0]) (by decide +kernel)
  by_cases hA5 : a≤(12100/10000)
  · have hg := small 1 (12100/10000) (5460/10000) (2981/10000) (2981/10000) (2981/10000) (by norm_num) (le_of_not_ge hA4) hA5
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    by_cases split0 : μ≤(2800/10000)*a*s
    · exact cell (F:=(2981/10000)) (Z:=(2981/10000)) (S:=(2981/10000)) (by push_cast; exact hg)
          (1/6) (2800/10000) (6810/10000) 14 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inl ⟨by norm_num,by norm_num⟩) (by norm_num) (by norm_num)
          (Or.inl rfl)
          (by norm_num; nlinarith only [hlo,has0]) (by norm_num; nlinarith only [split0,has0]) (by decide +kernel)
    exact cell (F:=(2981/10000)) (Z:=(2981/10000)) (S:=(2981/10000)) (by push_cast; exact hg)
        (2000/10000) (3500/10000) (7970/10000) 14 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inl ⟨by norm_num,by norm_num⟩) (by norm_num) (by norm_num)
        (Or.inl rfl)
        (by norm_num; nlinarith only [le_of_not_ge split0,has0]) (by norm_num; nlinarith only [hhi,has0]) (by decide +kernel)
  by_cases hA6 : a≤(14800/10000)
  · have hg := small (12100/10000) (14800/10000) (4650/10000) (2616/10000) (3165/10000) (2162/10000) (by norm_num) (le_of_not_ge hA5) hA6
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    by_cases split0 : μ≤(2760/10000)*a*s
    · exact cell (F:=(2616/10000)) (Z:=(3165/10000)) (S:=(2162/10000)) (by push_cast; exact hg)
          (1/6) (2760/10000) (6730/10000) 14 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inl ⟨by norm_num,by norm_num⟩) (by norm_num) (by norm_num)
          (Or.inl rfl)
          (by norm_num; nlinarith only [hlo,has0]) (by norm_num; nlinarith only [split0,has0]) (by decide +kernel)
    exact cell (F:=(2616/10000)) (Z:=(3165/10000)) (S:=(2162/10000)) (by push_cast; exact hg)
        (2000/10000) (3500/10000) (7970/10000) 14 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inl ⟨by norm_num,by norm_num⟩) (by norm_num) (by norm_num)
        (Or.inl rfl)
        (by norm_num; nlinarith only [le_of_not_ge split0,has0]) (by norm_num; nlinarith only [hhi,has0]) (by decide +kernel)
  by_cases hA7 : a≤2
  · have hg := small (14800/10000) 2 (3590/10000) (2050/10000) (3561/10000) (1288/10000) (by norm_num) (le_of_not_ge hA6) hA7
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    by_cases split0 : μ≤(2420/10000)*a*s
    · exact cell (F:=(2050/10000)) (Z:=(3561/10000)) (S:=(1288/10000)) (by push_cast; exact hg)
          (1/6) (2420/10000) (6210/10000) 14 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (Or.inl ⟨by norm_num,by norm_num⟩) (by norm_num) (by norm_num)
          (Or.inl rfl)
          (by norm_num; nlinarith only [hlo,has0]) (by norm_num; nlinarith only [split0,has0]) (by decide +kernel)
    exact cell (F:=(2050/10000)) (Z:=(3561/10000)) (S:=(1288/10000)) (by push_cast; exact hg)
        (2000/10000) (3500/10000) (7930/10000) 14 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inl ⟨by norm_num,by norm_num⟩) (by norm_num) (by norm_num)
        (Or.inl rfl)
        (by norm_num; nlinarith only [le_of_not_ge split0,has0]) (by norm_num; nlinarith only [hhi,has0]) (by decide +kernel)
  have hg := small 2 6 (1270/10000) (2050/10000) (4444/10000) (204/10000) (by norm_num) (le_of_not_ge hA7) ha6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases split0 : μ≤(2620/10000)*a*s
  · exact cell (F:=(2050/10000)) (Z:=(4444/10000)) (S:=(204/10000)) (by push_cast; exact hg)
        (1/6) (2620/10000) (6330/10000) 14 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inl ⟨by norm_num,by norm_num⟩) (by norm_num) (by norm_num)
        (Or.inl rfl)
        (by norm_num; nlinarith only [hlo,has0]) (by norm_num; nlinarith only [split0,has0]) (by decide +kernel)
  exact cell (F:=(2050/10000)) (Z:=(4444/10000)) (S:=(204/10000)) (by push_cast; exact hg)
      (2000/10000) (3500/10000) (7810/10000) 14 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inl ⟨by norm_num,by norm_num⟩) (by norm_num) (by norm_num)
      (Or.inl rfl)
      (by norm_num; nlinarith only [le_of_not_ge split0,has0]) (by norm_num; nlinarith only [hhi,has0]) (by decide +kernel)

end Borcea
