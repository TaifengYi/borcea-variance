import Borcea.CriticalRayPureMoment

namespace Borcea.LowDegreeCover
open FiniteExclusions CriticalRayCertificate

private structure CriticalPowers (m : ℕ) where
  primary : ℚ
  secondary : ℚ
  primary_ok : 0≤primary ∧ primary^11*((m:ℚ)+1)^3≤1
  secondary_ok : 0≤secondary ∧ secondary^275*((m:ℚ)+1)^63≤1

private def criticalPowers : (m : ℕ) → CriticalPowers m
  | 4 => ⟨181472828718311 / 281474976710656, 194675867279226 / 281474976710656, by decide +kernel, by decide +kernel⟩
  | 5 => ⟨172669934229777 / 281474976710656, 186712078895584 / 281474976710656, by decide +kernel, by decide +kernel⟩
  | 6 => ⟨165561178153012 / 281474976710656, 180233498818730 / 281474976710656, by decide +kernel, by decide +kernel⟩
  | 7 => ⟨159640295383786 / 281474976710656, 174803484592770 / 281474976710656, by decide +kernel, by decide +kernel⟩
  | 8 => ⟨154593715367077 / 281474976710656, 170149825443726 / 281474976710656, by decide +kernel, by decide +kernel⟩
  | 9 => ⟨150214729181557 / 281474976710656, 166092064283110 / 281474976710656, by decide +kernel, by decide +kernel⟩
  | 10 => ⟨146360405821994 / 281474976710656, 162504800520596 / 281474976710656, by decide +kernel, by decide +kernel⟩
  | 11 => ⟨142928104396192 / 281474976710656, 159297580351233 / 281474976710656, by decide +kernel, by decide +kernel⟩
  | 12 => ⟨139841817386090 / 281474976710656, 156403150360113 / 281474976710656, by decide +kernel, by decide +kernel⟩
  | 13 => ⟨137043808237749 / 281474976710656, 153770235058635 / 281474976710656, by decide +kernel, by decide +kernel⟩
  | 14 => ⟨134489268155588 / 281474976710656, 151358904643570 / 281474976710656, by decide +kernel, by decide +kernel⟩
  | 15 => ⟨132142778105709 / 281474976710656, 149137497141600 / 281474976710656, by decide +kernel, by decide +kernel⟩
  | 16 => ⟨129975894010127 / 281474976710656, 147080510938778 / 281474976710656, by decide +kernel, by decide +kernel⟩
  | 17 => ⟨127965454944677 / 281474976710656, 145167123898438 / 281474976710656, by decide +kernel, by decide +kernel⟩
  | 18 => ⟨126092370610586 / 281474976710656, 143380129045521 / 281474976710656, by decide +kernel, by decide +kernel⟩
  | 19 => ⟨124340734767042 / 281474976710656, 141705154333572 / 281474976710656, by decide +kernel, by decide +kernel⟩
  | 20 => ⟨122697165421595 / 281474976710656, 140130080541277 / 281474976710656, by decide +kernel, by decide +kernel⟩
  | 21 => ⟨121150305964427 / 281474976710656, 138644600132525 / 281474976710656, by decide +kernel, by decide +kernel⟩
  | 22 => ⟨119690442602595 / 281474976710656, 137239878210818 / 281474976710656, by decide +kernel, by decide +kernel⟩
  | _ => ⟨0,0,by norm_num,by norm_num⟩

def criticalBudget (m : ℕ) (secondary : Bool) : ℚ :=
  if secondary then 101/100-(328/625)*(criticalPowers m).secondary/m
  else 1-(22/49)*(criticalPowers m).primary/m

theorem criticalBudget_sound {m : ℕ} (hm : 0<m) {U : ℝ} (hU : 1≤U) (sec : Bool) :
    criticalBudget1710 sec m U ≤ (criticalBudget m sec:ℝ) := by
  cases sec
  · obtain ⟨h0,hb⟩ := (criticalPowers m).primary_ok
    have hs := primary_budget_le hm (M:=m) (b:=((criticalPowers m).primary:ℝ)) le_rfl zero_le_one hU (by exact_mod_cast h0)
      (by exact_mod_cast hb)
    simpa [criticalBudget] using hs
  · obtain ⟨h0,hb⟩ := (criticalPowers m).secondary_ok
    have hs := secondary_budget_le hm (M:=m) (b:=((criticalPowers m).secondary:ℝ)) le_rfl hU (by exact_mod_cast h0)
      (by exact_mod_cast hb)
    simpa [criticalBudget] using hs

end Borcea.LowDegreeCover

