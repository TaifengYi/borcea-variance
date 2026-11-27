import Borcea.EndpointTenthCellSound
import Borcea.EndpointTenthCellChecks
import Borcea.EndpointTenthCellProduct
import Borcea.EndpointTenthAngular
import Borcea.EndpointTenthLowFrom300

namespace Borcea
open BorceaVariance Set MeasureTheory TenthCells

private theorem tenth_tree_locate {X I : ℝ} (hX : 21≤X) (hXu : X≤4000)
    (hI : 75/1000≤I) (hIu : I≤1) :
    ∃ (b : Box) (p : Probe), b.Contains X I ∧ Good b p := by
  by_cases h0 : X≤30
  · apply tree0.locate _ _ valid0
    simp only [Box.Contains,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat]
    exact ⟨by linarith,by linarith,hI,hIu⟩
  by_cases h1 : X≤60
  · apply tree1.locate _ _ valid1
    simp only [Box.Contains,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat]
    exact ⟨by linarith,by linarith,hI,hIu⟩
  by_cases h2 : X≤150
  · apply tree2.locate _ _ valid2
    simp only [Box.Contains,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat]
    exact ⟨by linarith,by linarith,hI,hIu⟩
  by_cases h3 : X≤400
  · apply tree3.locate _ _ valid3
    simp only [Box.Contains,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat]
    exact ⟨by linarith,by linarith,hI,hIu⟩
  by_cases h4 : X≤1000
  · apply tree4.locate _ _ valid4
    simp only [Box.Contains,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat]
    exact ⟨by linarith,by linarith,hI,hIu⟩
  apply tree5.locate _ _ valid5
  simp only [Box.Contains,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat]
  exact ⟨by linarith,by linarith,hI,hIu⟩

theorem EndpointViolation.tenth_high_angular_from_hundred_thousand {m : ℕ} (hm : 100000≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : a≤1/10) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hI : 75/1000 ≤ (∑ j,(reciprocalFamily a ζ j).im^2)/(m:ℝ)) : False := by
  let X := (m:ℝ)*a^2
  let q := reciprocalFamily a ζ
  let I := (∑j,(q j).im^2)/(m:ℝ)
  let f (t : ℝ) := ‖originProduct q a t‖
  have hmR : 100000≤(m:ℝ) := by exact_mod_cast hm
  have hm0 : 0<(m:ℝ) := by linarith
  by_cases hlarge : 4000≤X
  · exact v.tenth_high_angular_of_mass_or (by omega) ha ζ hζ hI (by change 1000≤X; linarith) (Or.inr hlarge)
  have hlog : 23/2≤Real.log ((m:ℝ)+1) := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
    rw [←Real.exp_nat_mul]
    have hh := pow_le_pow_left₀ (Real.exp_pos 1).le (show Real.exp 1≤272/100 by linarith [Real.exp_one_lt_d9]) 23
    rw [←Real.exp_nat_mul] at hh
    norm_num at hh ⊢
    nlinarith only [hh,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤100000) (by linarith only [hmR] : 100000≤(m:ℝ)+1) 2]
  have hX : 21≤X := by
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
  obtain ⟨b,p,hb,hg⟩ := tenth_tree_locate hX (le_of_not_ge hlarge) hI hIu
  have hsize : 100000*a^2≤X := mul_le_mul_of_nonneg_right hmR (sq_nonneg a)
  have hR1 : (p.R:ℝ)≤1/10 := by
    have h := (Rat.cast_le (K:=ℝ)).mpr hg.2.2.2.1
    simpa using h
  have hR : a≤(p.R:ℝ) := by
    rcases hg.2.2.2.2.1 with hh|hh
    · simpa [hh] using ha
    · have hR0 : 0<(p.R:ℝ) := by exact_mod_cast hg.2.2.1
      have hhi : (b.u:ℝ)≤100000*(p.R:ℝ)^2 := by exact_mod_cast hh
      by_contra! hbad
      nlinarith only [hsize,hb.2.1,hhi,pow_lt_pow_left₀ hbad hR0.le (by decide : (2:ℕ)≠0)]
  obtain ⟨he,hs⟩ := v.tenth_cell_envelopes (by omega) ha ζ hζ hI hg hR
  have hf : Continuous f := by dsimp [f,originProduct,QuadraticTangZhang.originProduct]; fun_prop
  obtain ⟨H,⟨h0,h1⟩,hsmall⟩ := grid_sound hb hg hf (fun t=>norm_nonneg _) he hs
  have hraw := v.angular_fraction_test_cap (by omega) hR hR1 ζ hζ h0 h1
  change 1≤f H+‖mean q‖*(a*Real.exp (1+(m:ℝ)*(a*(1-H))^2/2))+
    X/(1-(p.R:ℝ))*(∫ t in (0:ℝ)..H,t*f t) at hraw
  rw [show (m:ℝ)*(a*(1-H))^2=X*(1-H)^2 by dsimp [X]; ring,Real.exp_add] at hraw
  have hmu := v.median_small_reciprocal (by omega) ha ζ hζ
  change ‖mean q‖≤9*a at hmu
  have hma : ‖mean q‖*a≤9*a^2 := by nlinarith only [mul_le_mul_of_nonneg_right hmu v.radius_pos.le]
  have hcost : ‖mean q‖*a*Real.exp 1 ≤ (fee b p:ℝ) := by
    simp only [fee,Rat.cast_min,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat]
    rw [mul_min_of_nonneg _ _ (by norm_num)]
    apply le_min
    · nlinarith only [mul_le_mul hma Real.exp_one_lt_d9.le (Real.exp_pos _).le (by positivity),
        pow_le_pow_left₀ v.radius_pos.le hR 2,sq_nonneg a]
    · nlinarith only [mul_le_mul hma Real.exp_one_lt_d9.le (Real.exp_pos _).le (by positivity),
        hsize,hb.2.1,sq_nonneg a]
  nlinarith only [hsmall,hraw,mul_le_mul_of_nonneg_right hcost (Real.exp_pos (X*(1-H)^2/2)).le]

/-- Both angular cases exclude the tenth disk from degree 100001. -/
theorem EndpointViolation.tenth_radius_gt_from100001 {m : ℕ} (hm : 100000 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots) :
    1/10 < a := by
  by_contra! ha
  have hmR : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  rcases le_total (75/1000 : ℝ) ((∑ j, (reciprocalFamily a ζ j).im^2) / (m : ℝ)) with hi | hi
  · exact v.tenth_high_angular_from_hundred_thousand hm ha ζ hζ hi
  · exact v.tenth_low_angle_from300 (by omega) ha ζ hζ ((div_le_iff₀ hmR).mp hi)

end Borcea




