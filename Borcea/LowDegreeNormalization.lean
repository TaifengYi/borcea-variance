import Borcea.LowDegreeCoverPhysical
import Borcea.SeventeenFiniteClosure
import Borcea.CentroidFactorGap
import Borcea.QuadraticNormalization

namespace Borcea.LowDegreeCover

open BorceaVariance FiniteExclusions FiniteCells

/-- Every strict counterexample in the finite degree range gives all four
coordinates of the inner cover. The mark-radius theorem bounds them uniformly. -/
theorem degreeBound_of_inner_energy {m : ℕ} (hm : 2≤m) (hm' : m+1≤350)
    (rule : ∀ w : Configuration m, (∑j,w.z j)=0 → variance (17/10) w.z<1 →
      1≤(∑j,‖w.z j‖^2)/((m:ℝ)+1) →
      (∃ c : ℂ, ∑ j, ‖w.z j-c‖^(17/10:ℝ)≤(m+1:ℕ)) → w.inCell inner → False)
    {p : ℝ} (hp : 17/10≤p) : DegreeBound (m+1) p := by
  apply DegreeBound.mono (p:=17/10) _ (by norm_num) hp
  intro z i
  by_contra hbad
  obtain ⟨y,a,c,ha,hi,hz,hcost,hfloor,hf⟩ := normalize_counterexample_quadratic_floor
    (by omega : 2≤m+1) (by norm_num : (1:ℝ)≤17/10) (by norm_num : (17/10:ℝ)<2) z i hbad
  have cost : ∑j, ‖y j-c‖^(17/10:ℝ)<(m+1:ℕ) := by simpa only [dist_eq_norm] using hcost
  have smallCost := trial_cost_mono_unit (by omega : 0<m+1) (by norm_num : 0<(33/20:ℝ))
    (by norm_num : (33/20:ℝ)≤17/10) (fun j=>‖y j-c‖) (fun _=>norm_nonneg _) cost
  have prod : ∏j,‖y j‖≤1 := by
    simpa [rootPoly,Polynomial.eval_prod] using (strict_centroid_product_33_20 y c hz smallCost).le
  have hd : (rootPoly y).derivative.eval (y i)≠0 := by
    intro e; have h := hf _ e; rw [dist_self] at h; linarith
  have hcard : (rootPoly y).derivative.roots.card=m := by
    rw [BorceaVariance.roots_card,Polynomial.natDegree_derivative]; simp [rootPoly]
  have ex := multiset_fin_enumeration (rootPoly y).derivative.roots
  rw [hcard] at ex
  obtain ⟨ζ,hζ⟩ := ex
  have hfar j : 1<‖(a:ℂ)-ζ j‖ := by
    have he : ζ j∈(rootPoly y).derivative.roots := by rw [← hζ]; simp
    simpa only [hi,dist_eq_norm] using hf _ (Polynomial.isRoot_of_mem_roots he)
  have hc := (critical_center_and_l1_33_20 (by omega : 0<m) y c hz smallCost.le ζ hζ).1
  let w : Configuration m := ⟨y,i,a,ha,hi,hd,ζ,hζ,hc,hfar,prod⟩
  have hv : variance (17/10) y<1 := by
    apply (ciInf_le (f:=fun c : ℂ => ((∑j,dist (y j) c^(17/10:ℝ))/((m+1:ℕ):ℝ))^(17/10:ℝ)⁻¹)
      ⟨0,by rintro _ ⟨d,rfl⟩; positivity⟩ c).trans_lt
    apply Real.rpow_lt_one (by positivity) _ (by norm_num)
    exact (div_lt_one (by positivity)).mpr hcost
  apply rule w hz hv (by simpa only [Nat.cast_add,Nat.cast_one] using hfloor) ⟨c,cost.le⟩
  have ht := seventeenTenths_finite_radius (by omega : 3≤m+1) hm' y i a hi c hz hcost (fun t h=>(hf t h).le)
  have hmax : finiteRadius1710 (m+1)≤5 := by unfold finiteRadius1710; split_ifs <;> norm_num
  have h5 := ht.le.trans (show (finiteRadius1710 (m+1):ℝ)≤5 by exact_mod_cast hmax)
  have hs := (secondMoment_reciprocal_lt_one (by omega : 0<m) a ζ hfar).le
  have hr := QuadraticTangZhang.norm_meanComplex_le_one (by omega : 0<m) _ hs
  exact ⟨⟨by simpa [inner] using ha,by simpa [inner] using h5⟩,
    ⟨by simpa [inner] using norm_nonneg (mean w.q),by simpa [inner,w,Configuration.q] using hr⟩,
    ⟨by simpa [inner] using QuadraticTangZhang.secondMoment_nonneg w.q,by simpa [inner,w,Configuration.q] using hs⟩,
    ⟨by simpa [inner] using Finset.prod_nonneg (s:=Finset.univ) (fun j _=>norm_nonneg (y j)),
     by simpa [inner,w] using prod⟩⟩

theorem degreeBound_of_inner {m : ℕ} (hm : 2≤m) (hm' : m+1≤350)
    (rule : ∀ w : Configuration m, (∑j,w.z j)=0 → variance (17/10) w.z<1 →
      (∃ c : ℂ, ∑ j, ‖w.z j-c‖^(17/10:ℝ)≤(m+1:ℕ)) → w.inCell inner → False)
    {p : ℝ} (hp : 17/10≤p) : DegreeBound (m+1) p :=
  degreeBound_of_inner_energy hm hm' (fun w hz hv _ => rule w hz hv) hp

end Borcea.LowDegreeCover
