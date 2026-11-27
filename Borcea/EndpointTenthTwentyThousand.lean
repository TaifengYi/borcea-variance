import Borcea.EndpointTenthTwentyThousandChecks
import Borcea.EndpointTenthCellProduct
import Borcea.EndpointTenthAngular
import Borcea.EndpointTenthWideFrom300

namespace Borcea
open BorceaVariance Set MeasureTheory TenthCells

private theorem tenth_twenty_thousand_tree_locate {X I : ℝ}
    (hX : 89/5≤X) (hXu : X≤4000) (hI : 9/40≤I) (hIu : I≤1) :
    ∃ (b : Box) (p : Probe), b.Contains X I ∧ ScaledGood 20000 b p := by
  by_cases h0 : X≤25
  · apply TwentyThousand.tree0.locateAt _ _ TwentyThousand.tree0Checked
    simp only [Box.Contains,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
    exact ⟨by linarith,by linarith,hI,hIu⟩
  by_cases h1 : X≤40
  · apply TwentyThousand.tree1.locateAt _ _ TwentyThousand.tree1Checked
    simp only [Box.Contains,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
    exact ⟨by linarith,by linarith,hI,hIu⟩
  by_cases h2 : X≤70
  · apply TwentyThousand.tree2.locateAt _ _ TwentyThousand.tree2Checked
    simp only [Box.Contains,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
    exact ⟨by linarith,by linarith,hI,hIu⟩
  by_cases h3 : X≤150
  · apply TwentyThousand.tree3.locateAt _ _ TwentyThousand.tree3Checked
    simp only [Box.Contains,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
    exact ⟨by linarith,by linarith,hI,hIu⟩
  by_cases h4 : X≤300
  · apply TwentyThousand.tree4.locateAt _ _ TwentyThousand.tree4Checked
    simp only [Box.Contains,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
    exact ⟨by linarith,by linarith,hI,hIu⟩
  by_cases h5 : X≤700
  · apply TwentyThousand.tree5.locateAt _ _ TwentyThousand.tree5Checked
    simp only [Box.Contains,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
    exact ⟨by linarith,by linarith,hI,hIu⟩
  by_cases h6 : X≤1500
  · apply TwentyThousand.tree6.locateAt _ _ TwentyThousand.tree6Checked
    simp only [Box.Contains,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
    exact ⟨by linarith,by linarith,hI,hIu⟩
  apply TwentyThousand.tree7.locateAt _ _ TwentyThousand.tree7Checked
  simp only [Box.Contains,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
  exact ⟨by linarith,by linarith,hI,hIu⟩

theorem EndpointViolation.tenth_high_angular_from_twenty_thousand {m : ℕ} (hm : 20000≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : a≤1/10) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hI : 9/40 ≤ (∑ j,(reciprocalFamily a ζ j).im^2)/(m:ℝ)) : False := by
  let X := (m:ℝ)*a^2
  let q := reciprocalFamily a ζ
  let I := (∑j,(q j).im^2)/(m:ℝ)
  let f (t : ℝ) := ‖originProduct q a t‖
  have hmR : 20000≤(m:ℝ) := by exact_mod_cast hm
  have hm0 : 0<(m:ℝ) := by linarith
  by_cases hlarge : 4000≤X
  · exact v.tenth_high_angular_of_mass_or (by omega) ha ζ hζ (by linarith only [hI]) (by change 1000≤X; linarith) (Or.inr hlarge)
  have hlog : 99/10≤Real.log ((m:ℝ)+1) := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    apply le_of_pow_le_pow_left₀ (by decide : (10:ℕ)≠0) (by positivity)
    rw [←Real.exp_nat_mul]
    have hh := pow_le_pow_left₀ (Real.exp_pos 1).le (show Real.exp 1≤27183/10000 by linarith [Real.exp_one_lt_d9]) 99
    rw [←Real.exp_nat_mul] at hh
    norm_num at hh ⊢
    nlinarith only [hh,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤20000) (by linarith only [hmR] : 20000≤(m:ℝ)+1) 10]
  have hX : 89/5≤X := by
    have ht := v.inner_reciprocal_moment (by omega) (by linarith) ζ hζ
    have hs := secondMoment_reciprocal_lt_one (by omega : 0<m) a ζ (fun j => by
      have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
      simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj))
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+a^2)
    dsimp only [X]
    nlinarith only [ht,hlog,mul_le_mul_of_nonneg_left h1 hm0.le,mul_le_mul_of_nonneg_left hs.le hm0.le]
  have hIu : I≤1 := by
    have hW := (v.gaussian_reciprocal_moments (by omega : 0<m) ζ hζ).1
    apply (div_le_one hm0).mpr
    refine le_trans (Finset.sum_le_sum (fun j _ => ?_)) hW
    calc (q j).im^2 = |(q j).im|^2 := (sq_abs _).symm
         _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
  obtain ⟨b,p,hb,hg⟩ := tenth_twenty_thousand_tree_locate hX (le_of_not_ge hlarge) hI hIu
  have hsize : 20000*a^2≤X := mul_le_mul_of_nonneg_right hmR (sq_nonneg a)
  have hR1 : (p.R:ℝ)≤1/10 := by
    have h := (Rat.cast_le (K:=ℝ)).mpr hg.2.2.2.1
    simpa using h
  have hR : a≤(p.R:ℝ) := by
    rcases hg.2.2.2.2.1 with hh|hh
    · simpa [hh] using ha
    · have hR0 : 0<(p.R:ℝ) := by exact_mod_cast hg.2.2.1
      have hhi : (b.u:ℝ)≤20000*(p.R:ℝ)^2 := by exact_mod_cast hh
      by_contra! hbad
      nlinarith only [hsize,hb.2.1,hhi,pow_lt_pow_left₀ hbad hR0.le (by decide : (2:ℕ)≠0)]
  have hu : 0≤b.u := Rat.cast_nonneg.mp ((by positivity : 0≤X).trans hb.2.1)
  have hOld := hg.good (by norm_num) (by norm_num) hu
  obtain ⟨he,hs⟩ := v.tenth_cell_envelopes (by omega) ha ζ hζ (by linarith only [hI]) hOld hR
  have hf : Continuous f := by dsimp [f,originProduct,QuadraticTangZhang.originProduct]; fun_prop
  obtain ⟨H,⟨h0,h1⟩,hsmall⟩ := grid_sound_at_fee hb hOld hf (fun t=>norm_nonneg _) he hs
    (F:=scaledFee 20000 b p) (mul_nonneg (by norm_num) (le_min (sq_nonneg _) (div_nonneg hu (by norm_num))))
    hg.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hraw := v.angular_fraction_test_cap (by omega) hR hR1 ζ hζ h0 h1
  change 1≤f H+‖mean q‖*(a*Real.exp (1+(m:ℝ)*(a*(1-H))^2/2))+
    X/(1-(p.R:ℝ))*(∫ t in (0:ℝ)..H,t*f t) at hraw
  rw [show (m:ℝ)*(a*(1-H))^2=X*(1-H)^2 by dsimp [X]; ring,Real.exp_add] at hraw
  have hmu := v.median_small_reciprocal (by omega) ha ζ hζ
  change ‖mean q‖≤9*a at hmu
  have hma : ‖mean q‖*a≤9*a^2 := by nlinarith only [mul_le_mul_of_nonneg_right hmu v.radius_pos.le]
  have hcost : ‖mean q‖*a*Real.exp 1 ≤ (scaledFee 20000 b p:ℝ) := by
    simp only [scaledFee,Rat.cast_min,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat]
    rw [mul_min_of_nonneg _ _ (by norm_num)]
    apply le_min
    · nlinarith only [mul_le_mul hma Real.exp_one_lt_d9.le (Real.exp_pos _).le (by positivity),
        pow_le_pow_left₀ v.radius_pos.le hR 2,sq_nonneg a]
    · nlinarith only [mul_le_mul hma Real.exp_one_lt_d9.le (Real.exp_pos _).le (by positivity),
        hsize,hb.2.1,sq_nonneg a]
  nlinarith only [hsmall,hraw,mul_le_mul_of_nonneg_right hcost (Real.exp_pos (X*(1-H)^2/2)).le]

/-- With the wide half-Gaussian bound, the entire tenth-radius disk is
excluded for every degree at least 20001. -/
theorem EndpointViolation.tenth_radius_gt_from20001_of_sector
    (sector : ∀ L c : ℂ, 0≤L.re → (54/100:ℝ)≤c.re → ‖c‖≤1 →
      (85/100:ℝ)≤(1+‖L‖)*‖∫t : ℝ in Ioi 0,Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖)
    {m : ℕ} (hm : 20000≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    1/10 < a := by
  by_contra! ha
  have hmR : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  rcases le_total (9/40:ℝ) ((∑ j,(reciprocalFamily a ζ j).im^2)/(m:ℝ)) with hi|hi
  · exact v.tenth_high_angular_from_twenty_thousand hm ha ζ hζ hi
  · apply v.tenth_wide_low_angle_from300 sector (by omega) ha ζ hζ
    linarith only [(div_le_iff₀ hmR).mp hi]

end Borcea
