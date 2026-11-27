import Borcea.EndpointOuterWindowGrid
import Borcea.EndpointOuterWindowInner
import Borcea.EndpointOuterWindowOuter
import Borcea.EndpointOuterLowDrift

namespace Borcea
open BorceaVariance OuterWindow

/-- Low real reciprocal drift is excluded across the compact annulus in every
degree from 300. Two finite window covers account for the mass below 300. -/
theorem EndpointViolation.compact_low_drift_from300 {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : 1/10≤a) (ha6 : a≤6) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hd : (mean (reciprocalFamily a ζ)).re≤1/300) : False := by
  rcases le_total a 1 with hs | h1
  · exact v.subunit_low_drift_from300 hm ha hs ζ hζ hd
  let q := reciprocalFamily a ζ
  let W := ∑j, ‖q j‖^2
  let M := ∑j, q j
  let J := ∑j, (q j).im^2
  let C := (∑j, q j^2).re
  let V := Real.sqrt W+‖M‖
  by_cases hbig : 300≤W
  · exact v.outer_low_drift_of_mass (by omega) h1 ha6 ζ hζ hd hbig
  have hm0 : 0<m := by omega
  have hmR : (299:ℝ)≤m := by exact_mod_cast hm
  have hmp : 0<(m:ℝ) := by exact_mod_cast hm0
  obtain ⟨hj,hN,hF⟩ := v.tenth_mass_moments_300 hm0 ha ha6 ζ hζ hd
  change J≤9/100*W at hj
  change ‖M‖≤26/100*W at hN
  change (m:ℝ)≤8*W at hF
  have hW : 0<W := by linarith only [hmR,hF]
  obtain ⟨_,_,hX,hA,hC,_,_⟩ := v.gaussian_reciprocal_moments hm0 ζ hζ
  change 0≤M.re at hX
  change a*J≤2*(1+a)*M.re at hA
  change C=W-2*J at hC
  have hD := hd
  change (∑j,(q j).re)/(m:ℝ)≤1/300 at hD
  rw [←Complex.re_sum,div_le_iff₀ hmp] at hD
  change M.re≤1/300*(m:ℝ) at hD
  have high : M.re/W ≤ 2/75 := (div_le_iff₀ hW).mpr (by linarith only [hD,hF])
  have finish (k P wl : ℚ) (cover : Covered k P wl 300 0 (2/75))
      (hk : 0≤(k:ℝ)) (hw : (wl:ℝ)≤W) (hc : W-(k:ℝ)*M.re≤C)
      (hp : a*Real.exp (1-a)≤(P:ℝ)) : False := by
    obtain ⟨b,check,bl,bu,rl,ru⟩ := cover W (M.re/W) hw (by norm_cast; linarith)
      (by norm_cast; exact div_nonneg hX hW.le) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using high)
    obtain ⟨valid,hs0,hs2,hc0,hpc⟩ := check
    have rL : (b.rl:ℝ)*W≤M.re := (le_div_iff₀ hW).mp rl
    have rU : M.re≤(b.ru:ℝ)*W := (div_le_iff₀ hW).mp ru
    have sq0 : 0≤(b.v:ℝ)-26/100*(b.hi:ℝ) := by simpa only [Rat.cast_zero,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_pow,Rat.cast_max,Rat.cast_one] using (Rat.cast_le (K:=ℝ)).mpr hs0
    have sq2 : (b.hi:ℝ)≤((b.v:ℝ)-26/100*(b.hi:ℝ))^2 := by simpa only [Rat.cast_zero,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_pow,Rat.cast_max,Rat.cast_one] using (Rat.cast_le (K:=ℝ)).mpr hs2
    have cap := (Real.sqrt_le_left sq0).mpr (bu.trans sq2)
    apply excludes b valid hm v ζ hζ h1
    refine ⟨bl,bu,rL,rU,?_,?_,hp.trans (by exact_mod_cast hpc),hj⟩
    · change (b.c:ℝ)*W≤C
      have H : (b.c:ℝ)≤max (82/100:ℝ) (1-(k:ℝ)*(b.ru:ℝ)) := by simpa only [Rat.cast_zero,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_pow,Rat.cast_max,Rat.cast_one] using (Rat.cast_le (K:=ℝ)).mpr hc0
      rcases le_max_iff.mp H with h|h
      · nlinarith only [mul_le_mul_of_nonneg_right h hW.le,hC,hj]
      · nlinarith only [mul_le_mul_of_nonneg_right h hW.le,mul_le_mul_of_nonneg_left rU hk,hc]
    · change V≤(b.v:ℝ)
      dsimp only [V]; linarith only [cap,hN,bu]
  by_cases h3 : a≤3
  · have floor : (m:ℝ)≤6*W := by
      by_cases h2 : a≤2
      · exact v.compact_slack_floor hm0 ζ hζ (c:=21/50) (by norm_num) (by norm_num)
          (by linarith) (by norm_num) (by linarith) (by norm_num) hd
      · exact physical_floor_of_scalars hm0 v ζ hζ (c:=21/50) (by norm_num) (by norm_num)
          (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h2)) (sub_nonneg.mpr h3),h3,le_of_not_ge h2])
          (by norm_num) hd
    apply finish 8 1 (299/6) innerCovered (by norm_num) (by norm_num; linarith only [hmR,floor])
    · have hJ : J≤4*M.re := (mul_le_mul_iff_right₀ v.radius_pos).mp (by
        nlinarith only [hA,mul_le_mul_of_nonneg_right h1 hX])
      norm_num; linarith only [hJ,hC]
    · norm_num
      rw [show 1-a=-(a-1) by ring,Real.exp_neg,←div_eq_mul_inv,div_le_one (Real.exp_pos _)]
      linarith only [Real.add_one_le_exp (a-1)]
  · have a3 := le_of_not_ge h3
    apply finish (16/3) (21/50) (299/8) outerCovered (by norm_num) (by norm_num; linarith only [hmR,hF])
    · have hJ : J≤8/3*M.re := (mul_le_mul_iff_right₀ v.radius_pos).mp (by
        nlinarith only [hA,mul_le_mul_of_nonneg_right a3 hX])
      norm_num; linarith only [hJ,hC]
    · norm_num
      have E : (50/7:ℝ)≤Real.exp 2 := by
        have h := exp_lower_quadratic_after_nat (x:=2) 2 (by norm_num)
        norm_num at h; linarith
      have E' := Real.add_one_le_exp (a-3)
      rw [show 1-a=-(a-1) by ring,Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),
        show a-1=2+(a-3) by ring,Real.exp_add]
      nlinarith only [a3,E',mul_le_mul_of_nonneg_right E (Real.exp_pos (a-3)).le]

end Borcea
