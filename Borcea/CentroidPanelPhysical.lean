import Borcea.CentroidPanelCover
import Borcea.CentroidCriticalPhysical

namespace Borcea.FiniteExclusions.Panel
open BorceaVariance CentroidCover SignedCover FiniteCells SharpLog CriticalCover Polynomial

/-- A critical reciprocal floor may depend on the degree band and the ordinary
product cap used on that branch of the cover. -/
def SupportsWith (F : ℚ → Band → Floor) : Prop := ∀ (P : ℚ) (t : Band) {m : ℕ},
  3≤t.lo → t.lo≤m → m≤t.hi → t.hi≤299 → P≤1 → (t.logLower:ℝ)≤Real.log ((m:ℝ)+1) →
  ∀ (z : Fin (m+1)→ℂ) (i : Fin (m+1)) (a : ℝ), 0≤a → z i=(a:ℂ) →
  ∀ c : ℂ, ∑j,z j=0 → (∑j,dist (z j) c^(17/10:ℝ)<(m+1:ℕ)) →
  (∀w,(rootPoly z).derivative.eval w=0 → 1<dist (z i) w) →
  ∀ U : ℝ, (∑j,‖z j‖^2)/((m+1:ℕ):ℝ)≤U →
    (((m+1:ℕ):ℝ)-2)/(((m+1:ℕ):ℝ)-1)*U≤(t.variance:ℝ) →
    ∏j,‖z j‖≤(P:ℝ) → LocalFloor (F P t) z a

theorem normalizedWith {R : Register} (support : Weighted.Supports R) {F : ℚ → Band → Floor}
    (floors : SupportsWith F) : Normalized (fun P t => Panel.check (F P t) R P t) := by
  intro P t tree radius verified m hL hm hmH hlog z i a ha hmax hi c hz cost hf U hU hUV hP
  obtain ⟨guard,pass⟩ := Bool.and_eq_true_iff.mp verified
  obtain ⟨hl,hh,p1⟩ := of_decide_eq_true guard
  obtain ⟨ζ,hζ,hcent,hr,hs,base,curv⟩ := physical_extra support t hL hm hmH hlog z i a ha hi c hz cost hf U hU hUV hP
    (floors P t hl hm hmH hh p1 hlog z i a ha hi c hz cost hf U hU hUV hP)
  have hd : (rootPoly z).derivative.eval (z i)≠0 := by
    intro he
    have h := hf _ he
    rw [dist_self] at h
    linarith
  have far (j : Fin m) : 1<‖(a:ℂ)-ζ j‖ := by
    have mem : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ]; simp
    simpa [hi,dist_eq_norm] using hf _ (isRoot_of_mem_roots mem)
  let w : LowDegreeCover.Configuration m := ⟨z,i,a,ha,hi,hd,ζ,hζ,hcent,far,
    hP.trans (by exact_mod_cast p1)⟩
  have h17 : ∑j, ‖z j-c‖^(17/10:ℝ) < (m+1:ℕ) := by simpa only [dist_eq_norm] using cost
  have mark := marked_product_le_twice z i c hz h17.le
  rw [hi,Complex.norm_real,Real.norm_of_nonneg ha] at mark
  have ext : Panel.Extra (F P t) R P t m a ‖mean (reciprocalFamily a ζ)‖ (secondMoment (reciprocalFamily a ζ))
      (factorMean (reciprocalFamily a ζ) a 1) := by
    refine ⟨base,?_⟩
    intro b hb bal brl bsl K hk N hN
    have upper : ∏j,‖z j‖≤((min P (2*b.ah):ℚ):ℝ) := by
      push_cast
      exact le_min hP (mark.trans (mul_le_mul_of_nonneg_left hb.2.1 (by norm_num : (0:ℝ)≤2)))
    exact Source14.necessary (by omega) hN w b _ _ K hb upper bal bsl (curv b hb ⟨bal,brl,bsl⟩) hk
  apply Panel.excludes hm hmH ext tree _ pass
  simpa only [Cell.Contains,Interval.Contains,Rat.cast_zero,Rat.cast_one] using
    (show (0≤a ∧ a≤(radius:ℝ)) ∧ (0≤‖mean (reciprocalFamily a ζ)‖ ∧ ‖mean (reciprocalFamily a ζ)‖≤1) ∧
      (0≤secondMoment (reciprocalFamily a ζ) ∧ secondMoment (reciprocalFamily a ζ)≤1) ∧
      (0≤(0:ℝ) ∧ (0:ℝ)≤1) from
      ⟨⟨ha,hmax⟩,⟨norm_nonneg _,hr⟩,⟨QuadraticTangZhang.secondMoment_nonneg _,hs⟩,le_rfl,zero_le_one⟩)

theorem normalized {R : Register} (support : Weighted.Supports R) {F : Floor} (floors : CriticalCover.Supports F) :
    Normalized (Panel.check F R) := by
  apply normalizedWith (F:=fun _ _ => F) support
  intro P t m hl hm hmH hh p1 hlog z i a ha hi c hz cost hf U hU hUV hP
  have h17 : ∑j, ‖z j-c‖^(17/10:ℝ) < (m+1:ℕ) := by simpa only [dist_eq_norm] using cost
  exact floors (by omega) (hmH.trans hh) z i a ha hi c hz h17.le

end Borcea.FiniteExclusions.Panel
