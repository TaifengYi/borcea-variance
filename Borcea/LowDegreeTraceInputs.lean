import Borcea.OrdinaryTablePhysical
import Borcea.LowDegreeGeneralTables

namespace Borcea.LowDegreeCover

open BorceaVariance FiniteCells FiniteExclusions

/-- Upper bound for the signed second ordinary inverse trace from a previously
verified lower bound on the real part of the critical reciprocal mean. -/
def traceUpper (m : ℕ) (b : Cell) (R : ℚ) : ℚ :=
  (b.s.hi-(m:ℚ)/4*(2*(max R 0)^2-b.r.hi^2))/3

theorem traceUpper_sound {m : ℕ} (w : Configuration m) (b : Cell) (hw : w.inCell b)
    (R : ℚ) :
    (secondMoment w.q-(m:ℝ)/4*(2*(max (R:ℝ) 0)^2-‖mean w.q‖^2))/3
      ≤ (traceUpper m b R : ℝ) := by
  have hr := pow_le_pow_left₀ (norm_nonneg (mean w.q)) hw.2.1.2 2
  have D := mul_le_mul_of_nonneg_left
    (sub_le_sub_left hr (2*(max (R:ℝ) 0)^2)) (show (0:ℝ)≤(m:ℝ)/4 by positivity)
  unfold traceUpper
  push_cast
  exact div_le_div_of_nonneg_right (sub_le_sub hw.2.2.1.2 D) (by norm_num)

/-- A call can use the output of a previous ordinary/critical support pair as R.
This operation can be repeated for both refinements in the finite certificate. -/
def ordinaryTraceCap? {m : ℕ} (T : OrdinaryTable (m+1)) (id : ℕ) (power : PowerRow)
    (logN : ℚ) (b : Cell) (R : ℚ) : Option ℚ :=
  (T.lookup id).bind fun row =>
    if row.mark.lo≤b.a.lo ∧ b.a.hi≤row.mark.hi ∧ 0≤power.x ∧ power.x≤b.a.lo then
      some (row.C+row.c*b.a.hi/m+row.k*b.r.hi/2+
        row.L*((m:ℚ)+1-power.lower)/m-logN/m+row.ell*traceUpper m b R)
    else none

theorem ordinaryTraceCap_sound {m : ℕ} (hm : 4≤m) (hn : m+1≤23)
    (T : OrdinaryTable (m+1)) (id : ℕ) (power : PowerRow) (logN : ℚ)
    (w : Configuration m) (hz : ∑j,w.z j=0) (c : ℂ)
    (hc : ∑j,‖w.z j-c‖^(17/10:ℝ)≤(m+1:ℕ)) (b : Cell) (hw : w.inCell b)
    {R J : ℚ} (hR : (R:ℝ)≤(mean w.q).re) (hlog : (logN:ℝ)≤Real.log ((m:ℝ)+1))
    (ok : ordinaryTraceCap? T id power logN b R=some J) : w.meanLog≤(J:ℝ) := by
  unfold ordinaryTraceCap? at ok
  rw [Option.bind_eq_some_iff] at ok
  obtain ⟨row,hit,ok⟩ := ok
  split at ok
  · rename_i valid
    obtain ⟨lo,hi,x,xa⟩ := valid
    cases ok
    have hp := (power.sound x xa).trans
      (Real.rpow_le_rpow (Rat.cast_nonneg.mpr (x.trans xa)) hw.1.1 (by norm_num))
    have h := T.meanLog hm hn hit w hz c hc b hw lo hi hp hR (Or.inr (traceUpper_sound w b hw R))
    have hd := div_le_div_of_nonneg_right hlog (Nat.cast_nonneg m : (0:ℝ)≤m)
    push_cast
    linarith only [h,hd]
  · contradiction

end Borcea.LowDegreeCover
