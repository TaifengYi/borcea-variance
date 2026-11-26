import Borcea.LowDegreeVarianceCaps
import Borcea.SupportRational
import Borcea.FiniteCells

namespace Borcea.LowDegreeCover

open FiniteExclusions

structure EnergyRow where
  mass : ℚ
  cap : ℚ
  valid : VarianceScan.slabCap 5 mass (VarianceScan.ordinaryCap 5) ≤ cap

structure LogRow where
  x : ℚ
  cap : ℚ
  valid : Support.logUpperOK x cap = true

structure PowerRow where
  x : ℚ
  lower : ℚ
  nonnegative : 0≤lower
  valid : lower^7≤x^11

theorem PowerRow.sound (r : PowerRow) {x : ℚ} (hx : 0≤r.x) (hr : r.x≤x) :
    (r.lower:ℝ) ≤ (x:ℝ)^(11/7:ℝ) := by
  have h0 : 0≤(x:ℝ) := by exact_mod_cast hx.trans hr
  apply (pow_le_pow_iff_left₀ (by exact_mod_cast r.nonnegative) (Real.rpow_nonneg h0 _) (by decide : 7≠0)).mp
  rw [← Real.rpow_mul_natCast h0,show (11/7:ℝ)*(7:ℕ)=(11:ℕ) by norm_num,Real.rpow_natCast]
  exact_mod_cast (r.valid.trans (pow_le_pow_left₀ hx hr 11))

def logFiveLower : ℚ := 16094379123/10000000000

theorem logFiveLower_sound : (logFiveLower:ℝ) ≤ Real.log 5 := by
  have hc : Support.logUpperOK (1/5) (-logFiveLower) = true := by decide +kernel
  have h := Support.logUpper_sound hc (by norm_num : (0:ℝ)<1/5) (by norm_num : (1/5:ℝ)≤((1/5:ℚ):ℝ))
  simpa only [Rat.cast_neg,one_div,Real.log_inv,neg_le_neg_iff] using h

structure ScalarTables where
  energy : ℕ → EnergyRow
  logs : ℕ → LogRow
  powers : ℕ → PowerRow

end Borcea.LowDegreeCover
