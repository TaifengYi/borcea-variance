import Borcea.CentroidWideLogRegister
import Borcea.SeventeenWeightedPhysical

namespace Borcea.FiniteExclusions.WideLog
open SignedCover

def index (x : ℚ) : Fin 512 :=
  ⟨min ((256*x).ceil.toNat-1) 511,lt_of_le_of_lt (min_le_right _ _) (by decide)⟩

def wide : Register :=
  ⟨fun x => upper (index x),fun x => (row (index x)).cap,fun _ => 19/25⟩

/-- The finer ordinary-root register is retained up to radius one half. -/
def register : Register where
  upper x := if x≤1/2 then SharpLog.register.upper x else wide.upper x
  cap x := if x≤1/2 then SharpLog.register.cap x else wide.cap x
  offset x := if x≤1/2 then SharpLog.register.offset x else wide.offset x

theorem supports : SharpLog.Weighted.Supports register := by
  intro n hn z i a ha hi c hz hcost hd u hau hu
  by_cases h : u≤1/2
  · simp only [register,if_pos h] at hu ⊢
    exact SharpLog.Weighted.fine_supports hn z i a ha hi c hz hcost hd u hau hu
  · simp only [register,if_neg h] at hu ⊢
    refine ⟨cap_nonneg _,?_⟩
    have bound := physical_log_cap hn z i a ha hi c hz hcost hd (index u) (hau.trans (Rat.cast_le.mpr hu))
    simpa only [wide,Rat.cast_div,Rat.cast_ofNat] using bound

end Borcea.FiniteExclusions.WideLog
