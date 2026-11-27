import Borcea.EndpointFiniteGaussianWindow

namespace Borcea
open Set MeasureTheory BorceaVariance
open scoped Interval

/-- The scalar Gaussian test used by the finite-window annular replay. The
window can end before the marked radius; a second cutoff starts the
median-segment tangent estimate. -/
theorem finite_window_scalar_of_integral_tail (Bnd τ : ℝ)
    {m : ℕ} (hm0 : 0<m) {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {h l : ℝ} (hh : 0<h) (hl : h≤l) (hl1 : l<1) (hla : l≤a)
    (hJ : let q := reciprocalFamily a ζ
      (∑j,(q j).im^2)≤23/100*(∑j,‖q j‖^2))
    (hfull0 : let q := reciprocalFamily a ζ
      let W := ∑ j, ‖q j‖^2
      let M := ∑ j,q j
      let Q := ∑ j,q j^2
      Bnd ≤ (Real.sqrt W+‖M‖)*‖∫u : ℝ in Ioi 0,
        Complex.exp (-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q)‖)
    (hTail : ‖∫u : ℝ in l..a,∏j,(1-(u:ℂ)*reciprocalFamily a ζ j)‖≤τ)
    (hD : let q := reciprocalFamily a ζ
      let W := ∑j,‖q j‖^2
      let X := (∑j,q j).re
      0<(W*l^2+2*W*l-2*X)/(2*(1+l)^2)) :
    let q := reciprocalFamily a ζ
    let W := ∑j,‖q j‖^2
    let X := (∑j,q j).re
    let C := (∑j,q j^2).re
    let V := Real.sqrt W+‖∑j,q j‖
    let S (u : ℝ) := W*u^3/(3*(1-u))
    let G (u : ℝ) := Real.exp (-X*u-C*u^2/2+S u)
    let φ := (W*l^2-2*X*l)/(2*(1+l))
    let d := (W*l^2+2*W*l-2*X)/(2*(1+l)^2)
    Bnd ≤ V/((m:ℝ)+1)*(a*Real.exp (1-a)) + V*((∫u in 0..h, S u*G u)+
      (∫u in h..l,G u)+τ + Real.exp (-h*X-C*h^2/2)/(X+h*C)) := by
  let q := reciprocalFamily a ζ
  let W := ∑j,‖q j‖^2
  let M := ∑j,q j
  let Q := ∑j,q j^2
  let V := Real.sqrt W+‖M‖
  let B (u : ℝ) := ∏j,(1-(u:ℂ)*q j)
  let F (u : ℝ) := Complex.exp (-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q)
  let S (u : ℝ) := W*u^3/(3*(1-u))
  let G (u : ℝ) := Real.exp (-M.re*u-Q.re*u^2/2+S u)
  let φ := (W*l^2-2*M.re*l)/(2*(1+l))
  let d := (W*l^2+2*W*l-2*M.re)/(2*(1+l)^2)
  obtain ⟨_,hWm,hM,_,hQr,hQn,_⟩ := v.gaussian_reciprocal_moments hm0 ζ hζ
  change (m:ℝ)≤(1+a)^2*W at hWm
  change 0≤M.re at hM
  change Q.re=W-2*(∑j,(q j).im^2) at hQr
  change ‖Q‖≤W at hQn
  change (∑j,(q j).im^2)≤23/100*W at hJ
  have hWp : 0<W := by
    by_contra! h'
    have h0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (1+a)) h'
    exact (not_le_of_gt (show 0<(m:ℝ) by exact_mod_cast hm0)) (hWm.trans h0)
  have hQ : 54/100*W≤Q.re := by linarith only [hQr,hJ]
  have hV0 : 0≤V := by dsimp [V]; positivity
  change 0<d at hD
  change Bnd≤V*‖∫u in Ioi 0,F u‖ at hfull0
  have hqn (j : Fin m) : ‖q j‖≤1 := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    have hh := v.outside _ (Polynomial.isRoot_of_mem_roots hj)
    change ‖((a:ℂ)-ζ j)⁻¹‖ ≤ 1
    rw [norm_inv]; exact inv_le_one_of_one_le₀ (by simpa only [v.mark_eq,dist_eq_norm] using hh.le)
  let s : Multiset ℂ := List.ofFn q
  have hs (x : ℂ) (hx : x∈s) : ‖x‖≤1 := by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (show x∈List.ofFn q from hx)
    exact hqn j
  have Hs : s.sum=M := by simp [s,M,List.sum_ofFn]
  have Hw : (s.map (fun q => ‖q‖^2)).sum=W := by simp [s,W,List.map_ofFn,List.sum_ofFn,Function.comp_def]
  have Hq : (s.map (fun q => q^2)).sum=Q := by simp [s,Q,List.map_ofFn,List.sum_ofFn,Function.comp_def]
  have HP (u : ℝ) : (s.map (fun q => 1-(u:ℂ)*q)).prod=B u := by
    simp [s,B,List.map_ofFn,List.prod_ofFn,Function.comp_def]
  have hcB : Continuous B := by dsimp [B]; fun_prop
  have hcF : Continuous F := by dsimp [F]; fun_prop
  have hIF : IntegrableOn F (Ioi 0) := by
    apply (integrable_exp_neg_mul_sq (by positivity : 0<(1/4)*W)).integrableOn.mono' hcF.aestronglyMeasurable
    apply ae_restrict_of_forall_mem measurableSet_Ioi; intro u hu
    dsimp [F]; rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
    rw [← Complex.ofReal_neg]
    simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    nlinarith only [mul_nonneg (le_of_lt hu) hM,mul_le_mul_of_nonneg_left hQ (sq_nonneg u),
      mul_nonneg (sq_nonneg u) hWp.le]
  have htri := wide_gaussian_triangle B F hcB hcF hIF (a:=a) hh.le
  have hcmp (u : ℝ) (hu : u∈Icc 0 l) : ‖B u-F u‖≤S u*G u ∧ ‖B u‖≤G u := by
    have hb := finite_gaussian_product_bound s hs hu.1 (hu.2.trans_lt hl1)
    dsimp only at hb
    rw [Hw,Hq,Hs,HP] at hb
    exact hb
  have hiS : ContinuousOn S (Icc 0 l) := by
    dsimp only [S]
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro u hu; have : 0<1-u := by linarith only [hu.2,hl1]
    positivity
  have hiG : ContinuousOn G (Icc 0 l) := by dsimp [G]; fun_prop
  have hI : IntervalIntegrable (fun u => S u*G u) volume 0 h := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hh.le]
    exact (hiS.mul hiG).mono (Icc_subset_Icc le_rfl hl)
  have hIl : IntervalIntegrable G volume h l := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hl]
    exact hiG.mono (Icc_subset_Icc hh.le le_rfl)
  have hi := intervalIntegral.norm_integral_le_of_norm_le (μ:=volume) hh.le
    (Filter.Eventually.of_forall (fun u (hu : u∈Ioc 0 h) => (hcmp u ⟨hu.1.le,hu.2.trans hl⟩).1)) hI
  have hmid := intervalIntegral.norm_integral_le_of_norm_le (μ:=volume) hl
    (Filter.Eventually.of_forall (fun u (hu : u∈Ioc h l) => (hcmp u ⟨hh.le.trans hu.1.le,hu.2⟩).2)) hIl
  have ht : ‖∫u in l..a,B u‖≤τ := hTail
  have hc := intervalIntegral.integral_add_adjacent_intervals (hcB.intervalIntegrable h l (μ:=volume)) (hcB.intervalIntegrable l a)
  have hts := norm_add_le (∫u in h..l,B u) (∫u in l..a,B u)
  rw [hc] at hts
  have hf := finite_gaussian_far_bound M Q hh hM (by linarith only [hQ,hWp])
  change ‖∫u in Ioi h,F u‖≤_ at hf
  have hm := v.middle_full_primitive_radius hm0 ζ hζ
  change ((m:ℝ)+1)*‖∫u in 0..a,B u‖≤a*Real.exp (1-a) at hm
  have hphys := (le_div_iff₀ (show 0<(m:ℝ)+1 by positivity)).mpr
    (show ‖∫u in 0..a,B u‖*((m:ℝ)+1)≤a*Real.exp (1-a) by linarith only [hm])
  change Bnd≤V/((m:ℝ)+1)*(a*Real.exp (1-a))+V*((∫u in 0..h,S u*G u)+(∫u in h..l,G u)+τ+
    Real.exp (-h*M.re-Q.re*h^2/2)/(M.re+h*Q.re))
  apply hfull0.trans
  have hbnd := htri.trans (add_le_add (add_le_add (add_le_add hphys (hts.trans (add_le_add hmid ht))) hi) hf)
  exact (mul_le_mul_of_nonneg_left hbnd hV0).trans_eq (by ring)

private theorem finite_window_scalar_of_integral (Bnd : ℝ)
    {m : ℕ} (hm0 : 0<m) {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {h l : ℝ} (hh : 0<h) (hl : h≤l) (hl1 : l<1) (hla : l≤a)
    (hJ : let q := reciprocalFamily a ζ
      (∑j,(q j).im^2)≤23/100*(∑j,‖q j‖^2))
    (hfull0 : let q := reciprocalFamily a ζ
      let W := ∑ j, ‖q j‖^2
      let M := ∑ j,q j
      let Q := ∑ j,q j^2
      Bnd ≤ (Real.sqrt W+‖M‖)*‖∫u : ℝ in Ioi 0,
        Complex.exp (-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q)‖)
    (hD : let q := reciprocalFamily a ζ
      let W := ∑j,‖q j‖^2
      let X := (∑j,q j).re
      0<(W*l^2+2*W*l-2*X)/(2*(1+l)^2)) :
    let q := reciprocalFamily a ζ
    let W := ∑j,‖q j‖^2
    let X := (∑j,q j).re
    let C := (∑j,q j^2).re
    let V := Real.sqrt W+‖∑j,q j‖
    let S (u : ℝ) := W*u^3/(3*(1-u))
    let G (u : ℝ) := Real.exp (-X*u-C*u^2/2+S u)
    let φ := (W*l^2-2*X*l)/(2*(1+l))
    let d := (W*l^2+2*W*l-2*X)/(2*(1+l)^2)
    Bnd ≤ V/((m:ℝ)+1)*(a*Real.exp (1-a)) + V*((∫u in 0..h, S u*G u)+
      (∫u in h..l,G u)+Real.exp (-φ)/d + Real.exp (-h*X-C*h^2/2)/(X+h*C)) := by
  let q := reciprocalFamily a ζ
  have hqn (j : Fin m) : ‖q j‖≤1 := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    have h := v.outside _ (Polynomial.isRoot_of_mem_roots hj)
    change ‖((a:ℂ)-ζ j)⁻¹‖ ≤ 1
    rw [norm_inv]; exact inv_le_one_of_one_le₀ (by simpa only [v.mark_eq,dist_eq_norm] using h.le)
  have ht := reciprocal_segment_tail q hqn (hh.trans_le hl) hla rfl (Complex.re_sum _ _)
    (v.gaussian_reciprocal_moments hm0 ζ hζ).2.2.1
    (fun u hu hua => v.segment_factor_budget hm0 ζ hζ (hh.le.trans (hl.trans hu)) hua) hD
  exact finite_window_scalar_of_integral_tail Bnd _ hm0 v ζ hζ hh hl hl1 hla hJ hfull0 ht hD

theorem EndpointViolation.finite_window_scalar_test
    (sector : ∀L c : ℂ,0≤L.re → (54/100:ℝ)≤c.re → ‖c‖≤1 →
      (85/100:ℝ)≤(1+‖L‖)*‖∫t : ℝ in Ioi 0,Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖)
    {m : ℕ} (hm0 : 0<m) {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {h l : ℝ} (hh : 0<h) (hl : h≤l) (hl1 : l<1) (hla : l≤a)
    (hJ : let q := reciprocalFamily a ζ
      (∑j,(q j).im^2)≤23/100*(∑j,‖q j‖^2))
    (hD : let q := reciprocalFamily a ζ
      let W := ∑j,‖q j‖^2
      let X := (∑j,q j).re
      0<(W*l^2+2*W*l-2*X)/(2*(1+l)^2)) :
    let q := reciprocalFamily a ζ
    let W := ∑j,‖q j‖^2
    let X := (∑j,q j).re
    let C := (∑j,q j^2).re
    let V := Real.sqrt W+‖∑j,q j‖
    let S (u : ℝ) := W*u^3/(3*(1-u))
    let G (u : ℝ) := Real.exp (-X*u-C*u^2/2+S u)
    let φ := (W*l^2-2*X*l)/(2*(1+l))
    let d := (W*l^2+2*W*l-2*X)/(2*(1+l)^2)
    85/100 ≤ V/((m:ℝ)+1)*(a*Real.exp (1-a)) + V*((∫u in 0..h, S u*G u)+
      (∫u in h..l,G u)+Real.exp (-φ)/d + Real.exp (-h*X-C*h^2/2)/(X+h*C)) := by
  let q := reciprocalFamily a ζ
  let W := ∑j, ‖q j‖^2
  let M := ∑j, q j
  let Q := ∑j, q j^2
  obtain ⟨_,hw,hM,_,hQr,hQn,_⟩ := v.gaussian_reciprocal_moments hm0 ζ hζ
  change (m:ℝ) ≤ (1+a)^2*W at hw
  change Q.re = W-2*(∑ j,(q j).im^2) at hQr
  change (∑ j,(q j).im^2) ≤ 23/100*W at hJ
  have hWp : 0<W := by
    by_contra! h
    exact (not_le_of_gt (show (0:ℝ)<m by exact_mod_cast hm0))
      (hw.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h))
  have hQ : 54/100*W≤Q.re := by linarith only [hWp,hQr,hJ]
  apply finite_window_scalar_of_integral (85/100) hm0 v ζ hζ hh hl hl1 hla
    hJ _ hD
  exact wide_sector_rescale M Q hWp hM hQ hQn (fun L c _ _ => sector L c)

theorem EndpointViolation.finite_window_narrow_scalar_test
    (sector : ∀L c : ℂ,0≤L.re → (81/100:ℝ)≤c.re → ‖c‖≤1 →
      (89/100:ℝ)≤(1+‖L‖)*‖∫t : ℝ in Ioi 0,Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖)
    {m : ℕ} (hm0 : 0<m) {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {h l : ℝ} (hh : 0<h) (hl : h≤l) (hl1 : l<1) (hla : l≤a)
    (hJ : let q := reciprocalFamily a ζ
      (∑j,(q j).im^2)≤9/100*(∑j,‖q j‖^2))
    (hD : let q := reciprocalFamily a ζ
      let W := ∑j,‖q j‖^2
      let X := (∑j,q j).re
      0<(W*l^2+2*W*l-2*X)/(2*(1+l)^2)) :
    let q := reciprocalFamily a ζ
    let W := ∑j,‖q j‖^2
    let X := (∑j,q j).re
    let C := (∑j,q j^2).re
    let V := Real.sqrt W+‖∑j,q j‖
    let S (u : ℝ) := W*u^3/(3*(1-u))
    let G (u : ℝ) := Real.exp (-X*u-C*u^2/2+S u)
    let φ := (W*l^2-2*X*l)/(2*(1+l))
    let d := (W*l^2+2*W*l-2*X)/(2*(1+l)^2)
    89/100 ≤ V/((m:ℝ)+1)*(a*Real.exp (1-a)) + V*((∫u in 0..h, S u*G u)+
      (∫u in h..l,G u)+Real.exp (-φ)/d + Real.exp (-h*X-C*h^2/2)/(X+h*C)) := by
  let q := reciprocalFamily a ζ
  let W := ∑j, ‖q j‖^2
  let M := ∑j, q j
  let Q := ∑j, q j^2
  obtain ⟨_,hw,hM,_,hQr,hQn,_⟩ := v.gaussian_reciprocal_moments hm0 ζ hζ
  change (m:ℝ) ≤ (1+a)^2*W at hw
  change Q.re = W-2*(∑ j,(q j).im^2) at hQr
  change (∑ j,(q j).im^2) ≤ 9/100*W at hJ
  have hWp : 0<W := by
    by_contra! h
    exact (not_le_of_gt (show (0:ℝ)<m by exact_mod_cast hm0))
      (hw.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h))
  have hQ : 81/100*W≤Q.re := by linarith only [hWp,hQr,hJ]
  apply finite_window_scalar_of_integral (89/100) hm0 v ζ hζ hh hl hl1 hla
    (by change (∑ j,(q j).im^2)≤23/100*W; linarith only [hJ,hWp]) _ hD
  exact sector_rescale M Q hWp hM hQ hQn (fun L c _ _ => sector L c)

end Borcea



