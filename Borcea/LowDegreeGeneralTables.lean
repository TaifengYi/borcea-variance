import Borcea.LowDegreeWitnesses
import Borcea.FiniteCells

namespace Borcea.LowDegreeCover
open FiniteExclusions

structure DegreeEnergyRow (n : ℕ) where
  mass : ℚ
  cap : ℚ
  valid : VarianceScan.slabCap n mass (VarianceScan.ordinaryCap n) ≤ cap

structure DegreeTables (n : ℕ) where
  energy : ℕ → DegreeEnergyRow n
  logs : ℕ → LogRow
  powers : ℕ → PowerRow
  logN : ℚ
  logOK : Support.logUpperOK (1/(n:ℚ)) (-logN) = true

theorem DegreeTables.logN_sound {n : ℕ} (hn : 0<n) (T : DegreeTables n) : (T.logN:ℝ)≤Real.log n := by
  have hpos : (0:ℝ)<n := by exact_mod_cast hn
  have h := Support.logUpper_sound T.logOK (x:=1/(n:ℝ)) (by positivity) (by push_cast; rfl)
  simpa only [Rat.cast_neg,one_div,Real.log_inv,neg_le_neg_iff] using h

end Borcea.LowDegreeCover
