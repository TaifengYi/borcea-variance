import Borcea.OrdinaryDegree5
import Borcea.LowDegreeOrdinaryDomain
import Borcea.LowDegreeLogBounds

namespace Borcea.LowDegreeCover.Degree5Local

open BorceaVariance FiniteCells FiniteExclusions FiniteExclusions.OrdinaryAngular

/-- The coefficients returned by the quintic row table directly bound the
critical logarithm on every leaf lying in the row's marked interval. -/
theorem meanLog_ordinary {id : Nat} {r : OrdinaryBound} (hit : ordinary id=some r)
    (w : Configuration 4) (hz : ∑j,w.z j=0) (c : ℂ)
    (hc : ∑j,‖w.z j-c‖^(17/10:ℝ)≤5) (b : Cell) (hw : w.inCell b)
    (hlo : r.mark.lo≤b.a.lo) (hhi : b.a.hi≤r.mark.hi) (hal : 0≤b.a.lo) :
    w.meanLog ≤ (r.C:ℝ)+r.c*(b.a.hi:ℝ)/4+r.k*(b.r.hi:ℝ)/2+
      r.L*(5-(b.a.lo:ℝ)^(11/7:ℝ))/4-Real.log 5/4 := by
  obtain ⟨row,hrow,rfl⟩ := Option.map_eq_some_iff.mp hit
  have verified := (Option.filter_eq_some_iff.mp hrow).2
  obtain ⟨hm,hbudget,hnum,hden,hell,hd,hk,hL⟩ := of_decide_eq_true verified
  have hmass : massExp row.p=11/7 := by simp [massExp,hnum,hden]
  have mark : row.p.mark.Contains w.a :=
    ⟨(Rat.cast_le.mpr hlo).trans hw.1.1,hw.1.2.trans (Rat.cast_le.mpr hhi)⟩
  have domainAt (j : Fin 4) : domain.Contains ‖(w.a:ℂ)-w.z (w.mark.succAbove j)‖ := by
    simpa [domain,FiniteCells.Interval.Contains] using w.ordinary_domain (by decide) (by decide) hz c hc j
  have power : (b.a.lo:ℝ)^(11/7:ℝ)≤w.a^(11/7:ℝ) :=
    Real.rpow_le_rpow (by exact_mod_cast hal) hw.1.1 (by norm_num)
  have h := row.p.log_average domain row.support (by decide : 2≤4) hm (by rw [hmass]; norm_num) hk
    (by rw [hell]) hL w.z w.mark w.a w.nonneg w.atMark mark hz w.simple w.critical w.enumeration
    5 (by rw [hmass]; exact MomentCertificate.seventeenTenths_sharpBudget w.z c hz hc)
    (by rw [hbudget]; norm_num) domainAt (β:=(mean w.q).re) le_rfl
  simp only [hell,Rat.cast_zero,zero_mul,zero_div,add_zero,hmass,Nat.cast_ofNat] at h
  norm_num only [show (4:ℝ)+1=5 by norm_num] at h
  have d := mul_le_mul_of_nonneg_left hw.1.2 (show 0≤(row.p.d:ℝ) by exact_mod_cast hd)
  have k := mul_le_mul_of_nonneg_left hw.2.1.2 (show 0≤(row.p.k:ℝ) by exact_mod_cast hk)
  have l := mul_le_mul_of_nonneg_left power (show 0≤(row.p.L:ℝ) by exact_mod_cast hL)
  change _ ≤ (row.p.C:ℝ)+row.p.d*(b.a.hi:ℝ)/4+row.p.k*(b.r.hi:ℝ)/2+
    row.p.L*(5-(b.a.lo:ℝ)^(11/7:ℝ))/4-Real.log 5/4
  dsimp only [Configuration.meanLog]
  change Real.log 5+(∑j,Real.log ‖(w.a:ℂ)-w.critical j‖)≤4*(row.p.C:ℝ)+
    row.p.d*w.a+row.p.k*4*‖mean w.q‖/2+row.p.L*(5-w.a^(11/7:ℝ)) at h
  norm_num only [Nat.cast_ofNat]
  linarith only [h,d,k,l]

end Borcea.LowDegreeCover.Degree5Local
