import Borcea.LowDegreeCover
import Borcea.FiniteCells148
import Borcea.FiniteRadial
import Borcea.FiniteCenteredTest
import Borcea.NearCircleSmallDegree

namespace Borcea.LowDegreeCover

open BorceaVariance FiniteCells FiniteExclusions

/-- A normalized configuration with a distinguished root and unit critical
clearance. Its four subdivision coordinates are determined by the roots. -/
structure Configuration (m : ℕ) where
  z : Fin (m+1) → ℂ
  mark : Fin (m+1)
  a : ℝ
  nonneg : 0 ≤ a
  atMark : z mark = (a : ℂ)
  simple : (rootPoly z).derivative.eval (z mark) ≠ 0
  critical : Fin m → ℂ
  enumeration : ((List.ofFn critical : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots
  centered : ∑ j, critical j = 0
  far : ∀ j, 1 < ‖(a:ℂ)-critical j‖
  product_le : ∏ j, ‖z j‖ ≤ 1

noncomputable def Configuration.q {m : ℕ} (w : Configuration m) := reciprocalFamily w.a w.critical

def Configuration.inCell {m : ℕ} (w : Configuration m) (c : Cell) :=
  c.Contains w.a ‖mean w.q‖ (secondMoment w.q) (∏ j, ‖w.z j‖)

def basicLeaf (m : ℕ) (V : ℚ) (h : Hint) (c : Cell) : Bool :=
  if h.rule = 23 then decide ((99999:ℚ)/100000 ≤ c.r.lo)
  else if h.rule = 15 then c.box.radialRejects m
  else if h.rule = 11 then c.box.rejectsCoefficient m c.m.hi V
  else c.box.rejects V || c.box.radialRejects m

theorem basicLeaf_sound {m : ℕ} (hm : 3 ≤ m) (hm12 : m ≤ 12)
    (w : Configuration m) (h : Hint) (c : Cell) (hw : w.inCell c)
    (V : ℚ) (hV : secondMoment w.critical ≤ V) : basicLeaf m V h c = false := by
  have hb := Cell.box_contains hw
  have hf (j) := (w.far j).le
  have hrad := radial_box_sound (by omega : 0 < m) w.a w.nonneg w.critical w.centered hf c.box hb
  unfold basicLeaf
  split
  · apply decide_eq_false
    intro hrl
    have hrl' := (Rat.cast_le (K := ℝ)).mpr hrl
    norm_num at hrl'
    have hr : (99999:ℝ)/100000 ≤ ‖mean w.q‖ := hrl'.trans hw.2.1.1
    exact small_degree_near_uniform_impossible hm hm12 w.z w.mark w.nonneg w.atMark w.simple
      w.critical w.enumeration w.centered w.far w.product_le hr
  · split
    · exact hrad
    · split
      · exact coefficient_box_sound (by omega) w.z w.mark w.nonneg w.atMark w.simple
          w.critical w.enumeration w.centered (fun j => norm_pos_iff.mp (zero_lt_one.trans (w.far j)))
          hb hw.2.2.2.2 hV
      · have hfeas := feasible_of_critical_family (by omega : 0 < m) w.a w.nonneg w.critical
          w.centered hf hV
        simp only [box_sound hfeas hb, hrad, Bool.false_or]

theorem remaining_basic {m : ℕ} (hm : 3 ≤ m) (hm12 : m ≤ 12) (w : Configuration m)
    (V : Cell → ℚ) (hV : ∀ {c}, w.inCell c → secondMoment w.critical ≤ V c)
    (tree : Tree) {c : Cell} (hw : w.inCell c) :
    ∃ hit ∈ remaining (fun h c => basicLeaf m (V c) h c) tree c, w.inCell hit.2 := by
  apply remaining_cover _ tree hw
  intro h b hp hb
  exact Bool.noConfusion (hp.symm.trans (basicLeaf_sound hm hm12 w h b hb (V b) (hV hb)))

end Borcea.LowDegreeCover
