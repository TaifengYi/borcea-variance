import Borcea.CentroidCriticalUniformBridge
import Borcea.CentroidPanelGeometry
import Borcea.FastCover

namespace Borcea.FiniteExclusions.RangeBridge
open BorceaVariance FiniteCells SharpLog CentroidCover SignedCover LowDegreeCover FastCover CriticalCover Polynomial

/-- A face of an atlas carries its own table of overlapping certified boxes. -/
def bankLeaf (F : ℚ → Band → Floor) (R : Register) (P : ℚ) (t : Band) (h : Hint) (c : Cell) : Bool :=
  Panel.leaf (F P t) R P t c.box h.code

def checks (F : ℚ → Band → Floor) (R : Register) (root : Region) (bank : ℚ → Bank)
    (P : ℚ) (t : Band) (tree : Tree) (c : Cell) : Bool :=
  decide (3 ≤ t.lo ∧ t.hi ≤ 299 ∧ P ≤ 1 ∧ root.val = c) && (bank P).test (bankLeaf F R P t) &&
    FastCover.check (fun j => ((bank P).get j).region) tree root

theorem joinTests {test : Hint → Cell → Bool} (mid : ℕ) {left right : Bank}
    (hl : left.test test = true) (hr : right.test test = true) :
    (Bank.join mid left right).test test = true := Bool.and_eq_true_iff.mpr ⟨hl,hr⟩

theorem checks_of {F : ℚ → Band → Floor} {R : Register} {root : Region} {bank : ℚ → Bank}
    {P : ℚ} {t : Band} {tree : Tree} {c : Cell}
    (dom : 3 ≤ t.lo ∧ t.hi ≤ 299 ∧ P ≤ 1 ∧ root.val = c)
    (boxes : (bank P).test (bankLeaf F R P t) = true)
    (cover : FastCover.check (fun j => ((bank P).get j).region) tree root = true) :
    checks F R root bank P t tree c = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true dom,boxes⟩,cover⟩

theorem commonFloor : Panel.SupportsWith (fun _ _ => sharedFloor) := by
  intro P t m hl hm hmH hh p1 hlog z i a ha hi c hz cost hf U hU hUV hP
  have h17 : ∑j, ‖z j-c‖^(17/10:ℝ) < (m+1:ℕ) := by simpa only [dist_eq_norm] using cost
  exact sharedFloor_supports (by omega) (hmH.trans hh) z i a ha hi c hz h17.le

theorem normalized (root : Region) (bank : ℚ → Bank) {F : ℚ → Band → Floor} {R : Register}
    (support : Weighted.Supports R) (floors : Panel.SupportsWith F) :
    Normalized (checks F R root bank) := by
  intro P t tree radius verified m hL hm hmH hlog z i a ha hmax hi c hz cost hf U hU hUV hP
  obtain ⟨pre,foot⟩ := Bool.and_eq_true_iff.mp verified
  obtain ⟨dom,valid⟩ := Bool.and_eq_true_iff.mp pre
  obtain ⟨hl,hh,p1,root_eq⟩ := of_decide_eq_true dom
  obtain ⟨ζ,hζ,hcent,hr,hs,base,curv⟩ := physical_extra support t hL hm hmH hlog z i a ha hi c hz cost hf U hU hUV hP
    (floors P t hl hm hmH hh p1 hlog z i a ha hi c hz cost hf U hU hUV hP)
  have hd : (rootPoly z).derivative.eval (z i)≠0 := by
    intro he
    have h := hf _ he
    rw [dist_self] at h
    linarith
  have far (j : Fin m) : 1<‖(a:ℂ)-ζ j‖ := by
    have hmem : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ]; simp
    simpa [hi,dist_eq_norm] using hf _ (isRoot_of_mem_roots hmem)
  let w : LowDegreeCover.Configuration m := ⟨z,i,a,ha,hi,hd,ζ,hζ,hcent,far,hP.trans (by exact_mod_cast p1)⟩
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
  have mem : root.val.Contains a ‖mean (reciprocalFamily a ζ)‖ (secondMoment (reciprocalFamily a ζ)) 0 := by
    rw [root_eq]
    simpa only [Cell.Contains,Interval.Contains,Rat.cast_zero,Rat.cast_one] using
      (show (0≤a ∧ a≤(radius:ℝ)) ∧ (0≤‖mean (reciprocalFamily a ζ)‖ ∧ ‖mean (reciprocalFamily a ζ)‖≤1) ∧
      (0≤secondMoment (reciprocalFamily a ζ) ∧ secondMoment (reciprocalFamily a ζ)≤1) ∧
      (0≤(0:ℝ) ∧ (0:ℝ)≤1) from
      ⟨⟨ha,hmax⟩,⟨norm_nonneg _,hr⟩,⟨QuadraticTangZhang.secondMoment_nonneg _,hs⟩,le_rfl,zero_le_one⟩)
  obtain ⟨j,hj⟩ := FastCover.covered _ tree foot mem
  exact Panel.leaf_sound hm hmH ext _ (Cell.box_contains hj) _ ((bank P).valid valid j)

end Borcea.FiniteExclusions.RangeBridge
