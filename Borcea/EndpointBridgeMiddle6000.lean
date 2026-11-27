import Borcea.EndpointBridgeMiddle10000
import Borcea.EndpointBridgeLog6000
import Borcea.EndpointBridgeRatioFloors
import Borcea.EndpointMiddleScaledCore

namespace Borcea
open BorceaVariance

theorem EndpointViolation.compact_ratio_middle_6000 {m : ℕ} (hm : 6000≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (ha6 : a≤6)
    (hlo : a*secondMoment (reciprocalFamily a ζ)/6≤(mean (reciprocalFamily a ζ)).re)
    (hhi : (mean (reciprocalFamily a ζ)).re≤(7/20)*a*secondMoment (reciprocalFamily a ζ))
    (hdev : a*secondMoment (reciprocalFamily a ζ)/4≤(∑j,|‖z j‖-1|)/((m:ℝ)+1)) : False := by
  by_cases big : 10000≤m
  · exact v.compact_ratio_middle_10000 big ζ hζ ha ha6 hlo hhi hdev
  by_cases ha2 : a≤1/5
  · exact v.inner_positive_drift_6000 (by omega) ha ha2 ζ hζ hlo
  have ha5 := le_of_not_ge ha2
  by_cases ha26 : a≤26/100
  · exact v.outer_log_6000 hm (by omega) ha5 (by linarith only [ha26]) ζ hζ hlo (Or.inl ha26)
  by_cases ha30 : a≤3/10
  · by_cases hμ : 21/100*a*secondMoment (reciprocalFamily a ζ)≤(mean (reciprocalFamily a ζ)).re
    · exact v.outer_log_6000 hm (by omega) ha5 (by linarith only [ha30]) ζ hζ hlo (Or.inr (Or.inl ⟨ha30,hμ⟩))
    · exact v.outer_moderate_curved_6000 (by omega) (le_of_not_ge ha26) (by linarith only [ha30]) ζ hζ hlo (le_of_not_ge hμ)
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
  have hmR : (6000:ℝ)≤m := by exact_mod_cast hm
  have hmp : 0<(m:ℝ) := by linarith only [hmR]
  change a*s/6≤μ at hlo
  change μ≤7/20*a*s at hhi
  have has0 := mul_nonneg hp.le hs0
  have small (l A t F Z S : ℝ) (hl : 0≤l) (hla : l≤a) (haA : a≤A)
      (ht : 0<t) (ht1 : t≤1) (hat : A*t≤1)
      (hc : 7/20*A^2*t^2 < (1-t)*(1-A*t))
      (hS : S≤t^2) (hS0 : 0≤S) (hF : F≤l*S) (hZ : Z≤l^2*S) :
      F≤a*s ∧ Z≤a^2*s ∧ S≤s := by
    have hs : S≤s := hS.trans (v.ratio_second_moment_floor (by omega) ζ hζ haA
      (by norm_num : (0:ℝ)≤7/20) ht ht1 hat hc hhi)
    exact ⟨hF.trans (mul_le_mul hla hs hS0 hp.le),
      hZ.trans (mul_le_mul (pow_le_pow_left₀ hl hla 2) hs hS0 (sq_nonneg _)),hs⟩
  have cell {F Z S : ℚ} (hG : (F:ℝ)≤a*s ∧ (Z:ℝ)≤a^2*s ∧ (S:ℝ)≤s)
      (k U B K : ℚ) (hF : 0<(F:ℝ)) (hZ : 1/20≤(Z:ℝ)) (hS : 0<(S:ℝ))
      (hk : 0<(k:ℝ)) (hk1 : (k:ℝ)≤1/4) (hb : 0<(B:ℝ)) (hb1 : (B:ℝ)<1) (hkb : (k:ℝ)≤B)
      (hc : ((k:ℝ)≤1/5 ∧ (B:ℝ)≤4/5) ∨ a≤1)
      (hU : 0≤(U:ℝ)) (hgap : 2*(U:ℝ)<B) (hK : K=14 ∨ (K=5 ∧ a≤1/2))
      (hl : (k:ℝ)*a*s≤μ) (hu : μ≤(U:ℝ)*a*s) (hcheck : CompactGaussian.price 6000 F Z S k U B K<93/100) : False := by
    have hY : 300≤a^2*((m:ℝ)*s) := by
      nlinarith only [mul_le_mul hmR (hZ.trans hG.2.1) (by norm_num) hmp.le]
    have hf := v.middle_integral_floor_of_core_from300 (by omega) ζ hζ
      (v.middle_core_of_mass (by omega) ha6 ζ hζ hY)
    have he := CompactGaussian.integral_le_price (by omega : 2≤m) v ζ hζ ha5 ha6 6000 F Z S k U B K
      (by norm_num) (by norm_num; exact hm) hF hG.1 (by linarith only [hZ]) hG.2.1 hS hG.2.2
      hk hk1 hb hb1 hkb hc hU hgap hK hl hu
    have hr := (Rat.cast_lt (K:=ℝ)).mpr hcheck
    simp only [Rat.cast_div,Rat.cast_ofNat] at hr
    linarith only [he,hf,hr]
  by_cases hA0 : a≤(3300/10000)
  · have hg := small (3000/10000) (3300/10000) (9490/10000) (2700/10000) (810/10000) (9000/10000) (by norm_num) (by linarith only [le_of_not_ge ha30]) hA0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    by_cases h21 : μ≤21/100*a*s
    · exact v.outer_moderate_curved_6000 (by omega) (le_of_not_ge ha26) (by linarith only [hA0]) ζ hζ hlo h21
    by_cases split0 : μ≤(2860/10000)*a*s
    · exact cell (F:=(2700/10000)) (Z:=(810/10000)) (S:=(9000/10000)) (by push_cast; exact hg)
        (2100/10000) (2860/10000) (6690/10000) 5 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inr (by linarith only [hA0])) (by norm_num) (by norm_num)
        (Or.inr ⟨rfl,by linarith only [hA0]⟩)
        (by norm_num; nlinarith only [le_of_not_ge h21,has0]) (by norm_num; nlinarith only [split0,has0]) (by decide +kernel)
    exact cell (F:=(2700/10000)) (Z:=(810/10000)) (S:=(9000/10000)) (by push_cast; exact hg)
        (2500/10000) (3500/10000) (7850/10000) 5 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inr (by linarith only [hA0])) (by norm_num) (by norm_num)
        (Or.inr ⟨rfl,by linarith only [hA0]⟩)
        (by norm_num; nlinarith only [le_of_not_ge split0,has0]) (by norm_num; nlinarith only [hhi,has0]) (by decide +kernel)
  by_cases hA1 : a≤(3600/10000)
  · have hg := small (3300/10000) (3600/10000) (9390/10000) (2900/10000) (959/10000) (8810/10000) (by norm_num) (le_of_not_ge hA0) hA1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    by_cases h21 : μ≤21/100*a*s
    · exact v.outer_moderate_curved_6000 (by omega) (le_of_not_ge ha26) (by linarith only [hA1]) ζ hζ hlo h21
    by_cases split0 : μ≤(3210/10000)*a*s
    · exact cell (F:=(2900/10000)) (Z:=(959/10000)) (S:=(8810/10000)) (by push_cast; exact hg)
        (2100/10000) (3210/10000) (7230/10000) 5 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inr (by linarith only [hA1])) (by norm_num) (by norm_num)
        (Or.inr ⟨rfl,by linarith only [hA1]⟩)
        (by norm_num; nlinarith only [le_of_not_ge h21,has0]) (by norm_num; nlinarith only [split0,has0]) (by decide +kernel)
    exact cell (F:=(2900/10000)) (Z:=(959/10000)) (S:=(8810/10000)) (by push_cast; exact hg)
        (2500/10000) (3500/10000) (7810/10000) 5 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inr (by linarith only [hA1])) (by norm_num) (by norm_num)
        (Or.inr ⟨rfl,by linarith only [hA1]⟩)
        (by norm_num; nlinarith only [le_of_not_ge split0,has0]) (by norm_num; nlinarith only [hhi,has0]) (by decide +kernel)
  by_cases hA2 : a≤(4200/10000)
  · have hg := small (3600/10000) (4200/10000) (9150/10000) (3010/10000) (1084/10000) (8370/10000) (by norm_num) (le_of_not_ge hA1) hA2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    by_cases split0 : μ≤(2190/10000)*a*s
    · exact cell (F:=(3010/10000)) (Z:=(1084/10000)) (S:=(8370/10000)) (by push_cast; exact hg)
        (1/6) (2190/10000) (5310/10000) 5 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inr (by linarith only [hA2])) (by norm_num) (by norm_num)
        (Or.inr ⟨rfl,by linarith only [hA2]⟩)
        (by norm_num; nlinarith only [hlo,has0]) (by norm_num; nlinarith only [split0,has0]) (by decide +kernel)
    exact cell (F:=(3010/10000)) (Z:=(1084/10000)) (S:=(8370/10000)) (by push_cast; exact hg)
        (2190/10000) (3500/10000) (7690/10000) 5 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inr (by linarith only [hA2])) (by norm_num) (by norm_num)
        (Or.inr ⟨rfl,by linarith only [hA2]⟩)
        (by norm_num; nlinarith only [le_of_not_ge split0,has0]) (by norm_num; nlinarith only [hhi,has0]) (by decide +kernel)
  by_cases hA3 : a≤(5000/10000)
  · have hg := small (4200/10000) (5000/10000) (8790/10000) (3240/10000) (1361/10000) (7720/10000) (by norm_num) (le_of_not_ge hA2) hA3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    by_cases split0 : μ≤(2790/10000)*a*s
    · exact cell (F:=(3240/10000)) (Z:=(1361/10000)) (S:=(7720/10000)) (by push_cast; exact hg)
        (1/6) (2790/10000) (6270/10000) 5 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inr (by linarith only [hA3])) (by norm_num) (by norm_num)
        (Or.inr ⟨rfl,by linarith only [hA3]⟩)
        (by norm_num; nlinarith only [hlo,has0]) (by norm_num; nlinarith only [split0,has0]) (by decide +kernel)
    exact cell (F:=(3240/10000)) (Z:=(1361/10000)) (S:=(7720/10000)) (by push_cast; exact hg)
        (2500/10000) (3500/10000) (7770/10000) 5 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inr (by linarith only [hA3])) (by norm_num) (by norm_num)
        (Or.inr ⟨rfl,by linarith only [hA3]⟩)
        (by norm_num; nlinarith only [le_of_not_ge split0,has0]) (by norm_num; nlinarith only [hhi,has0]) (by decide +kernel)
  by_cases hA4 : a≤(7000/10000)
  · have hg := small (5000/10000) (7000/10000) (7740/10000) (2990/10000) (1497/10000) (5990/10000) (by norm_num) (le_of_not_ge hA3) hA4
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    by_cases split0 : μ≤(2340/10000)*a*s
    · exact cell (F:=(2990/10000)) (Z:=(1497/10000)) (S:=(5990/10000)) (by push_cast; exact hg)
        (1/6) (2340/10000) (6290/10000) 14 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inr (by linarith only [hA4])) (by norm_num) (by norm_num)
        (Or.inl rfl)
        (by norm_num; nlinarith only [hlo,has0]) (by norm_num; nlinarith only [split0,has0]) (by decide +kernel)
    exact cell (F:=(2990/10000)) (Z:=(1497/10000)) (S:=(5990/10000)) (by push_cast; exact hg)
        (2340/10000) (3500/10000) (8290/10000) 14 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inr (by linarith only [hA4])) (by norm_num) (by norm_num)
        (Or.inl rfl)
        (by norm_num; nlinarith only [le_of_not_ge split0,has0]) (by norm_num; nlinarith only [hhi,has0]) (by decide +kernel)
  by_cases hA5 : a≤1
  · have hg := small (7000/10000) 1 (6280/10000) (2750/10000) (1930/10000) (3940/10000) (by norm_num) (le_of_not_ge hA4) hA5
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    by_cases split0 : μ≤(2820/10000)*a*s
    · exact cell (F:=(2750/10000)) (Z:=(1930/10000)) (S:=(3940/10000)) (by push_cast; exact hg)
        (1/6) (2820/10000) (6850/10000) 14 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inr (by linarith only [hA5])) (by norm_num) (by norm_num)
        (Or.inl rfl)
        (by norm_num; nlinarith only [hlo,has0]) (by norm_num; nlinarith only [split0,has0]) (by decide +kernel)
    exact cell (F:=(2750/10000)) (Z:=(1930/10000)) (S:=(3940/10000)) (by push_cast; exact hg)
        (2500/10000) (3500/10000) (8330/10000) 14 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inr (by linarith only [hA5])) (by norm_num) (by norm_num)
        (Or.inl rfl)
        (by norm_num; nlinarith only [le_of_not_ge split0,has0]) (by norm_num; nlinarith only [hhi,has0]) (by decide +kernel)
  by_cases hA6 : a≤2
  · have hF := v.ratio_outer_mass_floor (by omega) ζ hζ (by linarith only [le_of_not_ge hA5]) ha6 hhi
    have hs : (1100/10000)≤s := by
      have hsq := pow_le_pow_left₀ (by positivity : 0≤1+a) (by linarith only [hA6] : 1+a≤1+2) 2
      nlinarith only [mul_le_mul_of_nonneg_right hsq hs0,hfloor]
    have hz : (2500/10000)≤a^2*s := by
      have hs := pow_le_pow_left₀ (by positivity : 0≤1*(1+a)) (show 1*(1+a)≤a*(1+1) by linarith only [le_of_not_ge hA5]) 2
      nlinarith only [mul_le_mul_of_nonneg_right hs hs0,hfloor]
    have hg : (2050/10000)≤a*s ∧ (2500/10000)≤a^2*s ∧ (1100/10000)≤s := ⟨by linarith only [hF],hz,hs⟩
    by_cases split0 : μ≤(2880/10000)*a*s
    · exact cell (F:=(2050/10000)) (Z:=(2500/10000)) (S:=(1100/10000)) (by push_cast; exact hg)
        (1/6) (2880/10000) (6810/10000) 14 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inl ⟨by norm_num,by norm_num⟩) (by norm_num) (by norm_num)
        (Or.inl rfl)
        (by norm_num; nlinarith only [hlo,has0]) (by norm_num; nlinarith only [split0,has0]) (by decide +kernel)
    exact cell (F:=(2050/10000)) (Z:=(2500/10000)) (S:=(1100/10000)) (by push_cast; exact hg)
        (2000/10000) (3500/10000) (7930/10000) 14 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Or.inl ⟨by norm_num,by norm_num⟩) (by norm_num) (by norm_num)
        (Or.inl rfl)
        (by norm_num; nlinarith only [le_of_not_ge split0,has0]) (by norm_num; nlinarith only [hhi,has0]) (by decide +kernel)
  have hF := v.ratio_outer_mass_floor (by omega) ζ hζ (by linarith only [le_of_not_ge hA6]) ha6 hhi
  have hs : (200/10000)≤s := by
    have hsq := pow_le_pow_left₀ (by positivity : 0≤1+a) (by linarith only [ha6] : 1+a≤1+6) 2
    nlinarith only [mul_le_mul_of_nonneg_right hsq hs0,hfloor]
  have hz : (4400/10000)≤a^2*s := by
    have hs := pow_le_pow_left₀ (by positivity : 0≤2*(1+a)) (show 2*(1+a)≤a*(1+2) by linarith only [le_of_not_ge hA6]) 2
    nlinarith only [mul_le_mul_of_nonneg_right hs hs0,hfloor]
  have hg : (2050/10000)≤a*s ∧ (4400/10000)≤a^2*s ∧ (200/10000)≤s := ⟨by linarith only [hF],hz,hs⟩
  exact cell (F:=(2050/10000)) (Z:=(4400/10000)) (S:=(200/10000)) (by push_cast; exact hg)
      (1/6) (3500/10000) (7650/10000) 14 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inl ⟨by norm_num,by norm_num⟩) (by norm_num) (by norm_num)
      (Or.inl rfl)
      (by norm_num; nlinarith only [hlo,has0]) (by norm_num; nlinarith only [hhi,has0]) (by decide +kernel)

end Borcea
