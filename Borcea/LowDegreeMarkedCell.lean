import Borcea.LowDegreeMarkedProduct

namespace Borcea.LowDegreeCover

open FiniteCells BorceaVariance

def markedMassOK (m : ℕ) (c : Cell) (u : ℚ) : Bool := decide
  (0<u ∧ u<(m:ℚ)+1 ∧
    ((1≤u ∧ 0≤c.a.lo ∧ u^7≤c.a.lo^11) ∨ (u≤1 ∧ c.a.hi^11≤u^7)))

def productPowerCap (m : ℕ) (u : ℚ) : ℚ :=
  (u*((((m:ℚ)+1)-u)/m)^m)^7

/-- A single rational inequality for the whole marked interval. The
eleventh power of the product removes the fractional moment exponent. -/
theorem Configuration.productPowerCap_sound {m : ℕ} (hm : 0<m) (w : Configuration m)
    (hz : ∑j,w.z j=0) (z : ℂ) (budget : ∑j,‖w.z j-z‖^(17/10:ℝ)≤(m+1:ℕ))
    (c : Cell) (hw : w.inCell c) (u : ℚ) (ok : markedMassOK m c u) :
    (∏j,‖w.z j‖)^11 ≤ (productPowerCap m u:ℝ) := by
  obtain ⟨up,un,side⟩ := of_decide_eq_true ok
  have pos : 0<(u:ℝ) := by exact_mod_cast up
  have npos : (u:ℝ)<(m:ℝ)+1 := by exact_mod_cast un
  have mass := Real.rpow_nonneg w.nonneg (11/7:ℝ)
  have cancel (a : ℝ) (ha : 0≤a) : (a^(11/7:ℝ))^7=a^11 := by
    rw [← Real.rpow_mul_natCast ha]
    norm_num
  have sideR : 0≤((u:ℝ)-1)*(w.a^(11/7:ℝ)-u) := by
    rcases side with ⟨u1,h0,hs⟩ | ⟨u1,hs⟩
    · refine mul_nonneg (sub_nonneg.mpr (by exact_mod_cast u1)) (sub_nonneg.mpr ?_)
      apply (pow_le_pow_iff_left₀ pos.le mass (by decide : (7:ℕ)≠0)).mp
      rw [cancel w.a w.nonneg]
      exact (show (u:ℝ)^7≤(c.a.lo:ℝ)^11 by exact_mod_cast hs).trans
        (pow_le_pow_left₀ (by exact_mod_cast h0) hw.1.1 11)
    · refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by exact_mod_cast u1)) (sub_nonpos.mpr ?_)
      apply (pow_le_pow_iff_left₀ mass pos.le (by decide : (7:ℕ)≠0)).mp
      rw [cancel w.a w.nonneg]
      exact (pow_le_pow_left₀ w.nonneg hw.1.2 11).trans (by exact_mod_cast hs)
  have prod0 := Finset.prod_nonneg (s:=Finset.univ) (fun j _=>norm_nonneg (w.z j))
  have cap := pow_le_pow_left₀ (Real.rpow_nonneg prod0 (11/7:ℝ))
    (w.marked_product_section hm hz z budget pos npos sideR) 7
  rw [cancel _ prod0] at cap
  simpa only [productPowerCap,Rat.cast_pow,Rat.cast_div,Rat.cast_sub,Rat.cast_add,
    Rat.cast_one,Rat.cast_mul,Rat.cast_natCast] using cap

theorem Configuration.markedReject_sound {m : ℕ} (hm : 0<m) (w : Configuration m)
    (hz : ∑j,w.z j=0) (z : ℂ) (budget : ∑j,‖w.z j-z‖^(17/10:ℝ)≤(m+1:ℕ))
    (c : Cell) (hw : w.inCell c) (u : ℚ) (ok : markedMassOK m c u)
    (hlo : 0≤c.m.lo) (hbad : productPowerCap m u<c.m.lo^11) : False := by
  have lo := pow_le_pow_left₀ (show 0≤(c.m.lo:ℝ) by exact_mod_cast hlo) hw.2.2.2.1 11
  have bad : (productPowerCap m u:ℝ)<(c.m.lo:ℝ)^11 := by exact_mod_cast hbad
  exact bad.not_ge (lo.trans (w.productPowerCap_sound hm hz z budget c hw u ok))

end Borcea.LowDegreeCover
