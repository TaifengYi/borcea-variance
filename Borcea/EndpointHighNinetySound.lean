import Borcea.EndpointHighNinetyBoundary
import Borcea.EndpointHighDriftSound
import Borcea.EndpointBridgeHigh399
import Borcea.EndpointHighRatioRadius500From300

namespace Borcea.HighDrift.Ninety
open BorceaVariance FiniteCells MediumShape

theorem receipt_excludes {m : ℕ} (hm : 0<m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {s ρ j : ℝ} (hs : s=secondMoment (reciprocalFamily a ζ)) (hs0 : 0<s) (hs1 : s≤1)
    (hρ : (mean (reciprocalFamily a ζ)).re=ρ*a*s)
    (hj : j≤2*(1+a)*ρ) (hj0 : 0≤j) (hmean : ‖mean (reciprocalFamily a ζ)‖^2≤2*ρ*s)
    (hdev : a*s/4≤(∑ k, |‖z k‖-1|)/((m:ℝ)+1))
    (ray : Ray (reciprocalFamily a ζ) a ((m:ℝ)*s) ρ j)
    {b : Slab} (proof : Receipt b) (hb : fits b a s ρ m j (∏k,‖(a:ℂ)-ζ k‖)) : False := by
  induction proof with
  | old cert => exact HighDrift.receipt_excludes hm v ζ hζ hs hs0 hs1 hρ hj hj0 hmean hdev ray cert hb
  | splitBox b d t _ _ lh rh =>
    obtain ⟨H,HD⟩ := hb
    rcases contains_split H d t with x|x
    · exact lh ⟨x,HD⟩
    · exact rh ⟨x,HD⟩
  | splitD b t _ _ lh rh =>
    obtain ⟨H,dl,du⟩ := hb
    rcases le_total (∏k,‖(a:ℂ)-ζ k‖) (t:ℝ) with d|d
    · exact lh ⟨H,dl,Or.inr d⟩
    · exact rh ⟨H,d,du⟩
  | leaf b q ctl grd hprice =>
    apply leaf_excludes hm v ζ hζ hs hs0 hs1 hρ hj hj0 hmean ray ctl hprice hb
    intro floors mh hp h1
    exact cost_sound hm v ζ hζ hs hρ b q hb floors hdev mh
      (by exact_mod_cast ctl.2.2.2.2.2.2.1) (by exact_mod_cast ctl.1)
      (by exact_mod_cast ctl.2.2.1) (by exact_mod_cast ctl.2.2.2.1) hp h1 grd

theorem exclude_from299
    (certificate : Receipt ⟨⟨⟨19/50,1/2⟩,⟨0,1⟩,⟨7/20,4⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩)
    {m : ℕ} (hm : 299≤m) {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ}
    (v : EndpointViolation z i a) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 38/100≤a)
    (hr : 7/20*a*secondMoment (reciprocalFamily a ζ)≤(mean (reciprocalFamily a ζ)).re) : False := by
  have upper := (v.radius_lt_nine_quarters_from300 hm).le
  have six : a≤6 := by linarith only [upper]
  have dev := (v.six_deviation_gt_from300 hm six ζ hζ).le
  by_cases top : 399≤m
  · exact v.compact_ratio_high_399 top ζ hζ ha six hr dev
  by_cases half : 1/2≤a
  · exact v.high_ratio_radius500_from300 hm ζ hζ half hr
  have hm0 : 0<m := by omega
  obtain ⟨ρ,j,ray,hs,hs1,hj,hj1,cap,hρ,meanb⟩ := physical_ray hm0 v ζ hζ upper
  let s := secondMoment (reciprocalFamily a ζ)
  have ap := v.radius_pos
  have rp : 7/20≤ρ := by
    rw [hρ] at hr
    exact (mul_le_mul_iff_left₀ (mul_pos ap hs)).mp (by nlinarith only [hr])
  have ru : ρ≤4 := by
    by_contra! bad
    have el := ratio_energy hm0 _ hs rfl hρ
    have flo := v.floor;rw [←hζ,v.mark_eq] at flo
    have sf : 1/(1+a)^2≤s := by
      simpa [s,secondMoment,QuadraticTangZhang.secondMoment,reciprocalFamily,List.sum_ofFn,
        Function.comp_def,Complex.normSq_eq_norm_sq,dist_eq_norm,←inv_pow] using flo
    have k1 := (div_le_iff₀ (sq_pos_of_pos (by positivity : 0<1+a))).mp sf
    have k2 := pow_le_pow_left₀ (by positivity : 0≤1+a) (by linarith only [ha] : 1+a≤4*a) 2
    have k3 := pow_lt_pow_left₀ bad (by norm_num : (0:ℝ)≤4) (by decide : (2:ℕ)≠0)
    change ρ^2*a^2*s≤1 at el
    nlinarith only [k1,mul_le_mul_of_nonneg_right k2 hs.le,mul_lt_mul_of_pos_right k3 (mul_pos (sq_pos_of_pos ap) hs),el]
  have hD : 1≤∏k,‖(a:ℂ)-ζ k‖ := by
    apply Finset.one_le_prod;intro k _
    have hf : ζ k∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    simpa only [v.mark_eq,dist_eq_norm] using (v.outside _ (Polynomial.isRoot_of_mem_roots hf)).le
  apply receipt_excludes hm0 v ζ hζ rfl hs hs1 hρ cap hj meanb dev ray certificate
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,Or.inl rfl⟩
  · norm_num [Interval.Contains]
    exact ⟨by linarith only [ha],le_of_not_ge half⟩
  · simpa [Interval.Contains] using And.intro hs.le hs1
  · simpa [Interval.Contains] using And.intro rp ru
  · constructor <;> simp only [Rat.cast_ofNat] <;> exact_mod_cast (by omega : _)
  · simpa [Interval.Contains] using And.intro hj hj1
  · simpa using hD

end Borcea.HighDrift.Ninety
