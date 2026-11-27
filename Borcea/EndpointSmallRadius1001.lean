import Borcea.EndpointInnerLowRadialCover
import Borcea.EndpointModerateTwentyFrom300
import Borcea.EndpointBridgeRadius105

namespace Borcea
open BorceaVariance FiniteCells InnerRadial

/-- The marked-mass inequality excludes the twelve-hundredths disk in the entire first thousand degrees of the continuation. -/
theorem EndpointViolation.radius_gt_twelve_hundredths_up_to1001 {m : ℕ} (hm : 299≤m) (hU : m≤1000)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) : 0.12<a := by
  by_contra! hA
  have h0 := (v.tenth_radius_gt_from300 hm ζ hζ).le
  have H := (CompactFock.compact_mass_thresholds hm v ζ hζ h0 (by linarith only [hA])).2.1 (by linarith only [hA])
  try dsimp only at H
  have bound := mul_le_mul (show (m:ℝ)≤1000 by exact_mod_cast hU)
    (pow_le_pow_left₀ v.radius_pos.le hA 2) (sq_nonneg a) (by norm_num : (0:ℝ)≤1000)
  linarith only [H,bound]

/-- Apply a signed-terminal bank on a subinterval of the one-fifth disk. -/
theorem EndpointViolation.small_radius_bank {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {aI nI : Interval} (h0 : 21/200≤a) (hA : a≤1/5)
    (ha : aI.Contains a) (hn : nI.Contains ((m:ℝ)+1))
    (h : Valid ⟨aI,nI,⟨1/6,0.75⟩,⟨0,1⟩⟩) : False := by
  by_cases mod : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ)
  · exact v.moderate_twenty_from300 hm (by linarith only [h0]) hA ζ hζ mod
  obtain ⟨r,hlo,_,re,hs,h1,_⟩ := v.inner_stage_coordinates hm ζ hζ h0 (by linarith only [hA]) (by linarith only [le_of_not_ge mod])
  have hi := v.fifth_drift_lt_from300 hm hA ζ hζ
  rw [re] at hi
  have pos : 0<a*secondMoment (reciprocalFamily a ζ) := mul_pos v.radius_pos (lt_of_lt_of_le (by norm_num) hs)
  have ru : r≤3/4 := by
    apply (mul_le_mul_iff_left₀ pos).mp
    linarith only [hi.le]
  have d : 1≤∏j,‖(a:ℂ)-ζ j‖ := Finset.one_le_prod fun j _ => by
    have hj : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    simpa only [v.mark_eq,dist_eq_norm] using (v.outside _ (Polynomial.isRoot_of_mem_roots hj)).le
  have cap := QuadraticTangZhang.norm_meanComplex_le_one (by omega : 0<m) (reciprocalFamily a ζ) h1
  exact h hm v ζ hζ r re ha hn ⟨by simpa using hlo,by change r≤(0.75:ℝ); linarith only [ru]⟩
    ⟨by simpa using one_div_nonneg.mpr (zero_le_one.trans d),by simpa only [Rat.cast_one,one_div] using inv_le_one_of_one_le₀ d⟩
    hs h1 ((Complex.abs_im_le_norm _).trans cap)

end Borcea