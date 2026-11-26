import Borcea.LowDegreeScalarChecker
import Borcea.LowDegreeEnergy
import Borcea.LowDegreeJensen
import Borcea.LowDegreeNormalization
import Borcea.LowDegreeWitnesses
import Borcea.QuarticVarianceScanData

namespace Borcea.LowDegreeCover.QuarticScalar

open FiniteCells BorceaVariance FiniteExclusions

def energy : ℚ := 113020/100000
def logDegree : ℚ := 1386294360/1000000000

private theorem logDegree_le : (logDegree:ℝ)≤Real.log 4 := by
  have test : Support.logUpperOK (1/4) (-logDegree) := by decide +kernel
  have h := Support.logUpper_sound test (by norm_num : (0:ℝ)<1/4) (by norm_num : (1/4:ℝ)≤((1/4:ℚ):ℝ))
  simpa only [Rat.cast_neg,one_div,Real.log_inv,neg_le_neg_iff] using h

def yBound (a : ℚ) := (4/3)*(energy+a^2)

/-- On a quartic only two logarithm lookups and the global energy scan are
needed to evaluate all leaves, even on the highest ordinary-product slab. -/
def accepts (logs : ℕ → LogRow) (h : Hint) (b : Cell) : Bool :=
  let y := logs (h.code/4096)
  let logS := (logs (h.code/32%128)).cap
  decide (0≤b.a.lo ∧ 0<yBound b.a.hi ∧ yBound b.a.hi≤y.x) &&
    scalarLeaf 3 b h.rule energy (varianceBound 3 b.box energy) (y.cap/2-logDegree/3) logS

def Covered (b : Cell) : Prop :=
  ∀ w : Configuration 3, (∑j,w.z j)=0 → variance (17/10) w.z<1 → w.inCell b → False

theorem of_checks (logs : ℕ→LogRow) (tree : Tree) (b : Cell)
    (checked : checks (accepts logs) tree b) : Covered b := by
  intro w hz hv hw
  have hU := VarianceScan.variance_cap_4 w.z hz hv
  have hu : (∑j,‖w.z j‖^2)/((3:ℝ)+1)≤(energy:ℝ) := by
    norm_num [energy] at hU ⊢
    exact hU
  apply excludes _ tree checked hw
  intro tag box ok hit
  obtain ⟨tests,leaf⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ha,hY,hr⟩ := of_decide_eq_true tests
  let row := logs (tag.code/4096)
  have hy : Real.log ((yBound box.a.hi:ℚ):ℝ)≤(row.cap:ℝ) :=
    Support.logUpper_sound row.valid (by exact_mod_cast hY) (by exact_mod_cast hr)
  have Yeq : ((yBound box.a.hi:ℚ):ℝ)=4/3*((energy:ℝ)+(box.a.hi:ℝ)^2) := by
    simp only [yBound,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_add,Rat.cast_ofNat]
  have Ypos := (Rat.cast_lt (K:=ℝ)).mpr hY
  rw [Rat.cast_zero,Yeq] at Ypos
  have jensen := w.meanLog_jensen (by decide : 0<3) hz hu hit.1.2 (by
    norm_num only [Nat.cast_ofNat,show (3:ℝ)+1=4 by norm_num]; exact Ypos)
  norm_num only [Nat.cast_ofNat,show (3:ℝ)+1=4 by norm_num] at jensen
  rw [Yeq] at hy
  have J : w.meanLog≤((row.cap/2-logDegree/3:ℚ):ℝ) := by
    push_cast only [Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat]
    linarith only [jensen,hy,logDegree_le]
  have reject := scalarLeaf_sound (by decide : 3≤3) w box tag.rule hit
    (w.mark_sq hz hu) (w.varianceBound_sound (by decide) hz box hit ha hu) J
    (logS:=(logs (tag.code/32%128)).cap)
  exact Bool.noConfusion (leaf.symm.trans reject)

theorem join (b : Cell) (axis : Axis) (l : Covered (b.halve Interval.left axis))
    (r : Covered (b.halve Interval.right axis)) : Covered b := by
  intro w hz hv hw
  rcases Cell.cover hw axis with h | h
  · exact l w hz hv h
  · exact r w hz hv h

theorem degreeBound_of_cover (proof : Covered inner) {p : ℝ} (hp : 17/10≤p) : DegreeBound 4 p := by
  exact degreeBound_of_inner (m:=3) (by decide) (by decide) (fun w hz hv _ => proof w hz hv) hp

end Borcea.LowDegreeCover.QuarticScalar
