import Borcea.SeventeenFineBounds
import Borcea.SeventeenWeighted110
import Borcea.SeventeenWeighted112
import Borcea.SeventeenWeighted115
import Borcea.SeventeenWeighted119

namespace Borcea.FiniteExclusions.SharpLog
open BorceaVariance FiniteCells

theorem weighted110to111_bound {n : ℕ} (hn : 110 ≤ n) (hN : n ≤ 111) {p : ℝ} (hp : 17/10 ≤ p) :
    DegreeBound n p := by
  let e : Range := ⟨110,111,54,13/4,2296/1000⟩
  apply degreeBound_of_atlasWith (Weighted.accepts register) (Weighted.normalized Weighted.fine_supports) e
    (.split 4 weighted110to111High weighted110to111HighTree (.low weighted110to111Low weighted110to111LowTree))
    _ (by decide +kernel) hn hN hp
  refine ⟨by decide,by decide +kernel,weighted110to111High_accepted,by decide +kernel,?_⟩
  rw [show (2:ℚ)⁻¹^4 = 1/16 by norm_num]
  exact weighted110to111Low_accepted

theorem weighted112to114_bound {n : ℕ} (hn : 112 ≤ n) (hN : n ≤ 114) {p : ℝ} (hp : 17/10 ≤ p) :
    DegreeBound n p := by
  let e : Range := ⟨112,114,54,13/4,2307/1000⟩
  apply degreeBound_of_atlasWith (Weighted.accepts register) (Weighted.normalized Weighted.fine_supports) e
    (.split 4 weighted112to114High weighted112to114HighTree (.low weighted112to114Low weighted112to114LowTree))
    _ (by decide +kernel) hn hN hp
  refine ⟨by decide,by decide +kernel,weighted112to114High_accepted,by decide +kernel,?_⟩
  rw [show (2:ℚ)⁻¹^4 = 1/16 by norm_num]
  exact weighted112to114Low_accepted

theorem weighted115to118_bound {n : ℕ} (hn : 115 ≤ n) (hN : n ≤ 118) {p : ℝ} (hp : 17/10 ≤ p) :
    DegreeBound n p := by
  let e : Range := ⟨115,118,55,13/4,2321/1000⟩
  apply degreeBound_of_atlasWith (Weighted.accepts register) (Weighted.normalized Weighted.fine_supports) e
    (.split 4 weighted115to118High weighted115to118HighTree (.low weighted115to118Low weighted115to118LowTree))
    _ (by decide +kernel) hn hN hp
  refine ⟨by decide,by decide +kernel,weighted115to118High_accepted,by decide +kernel,?_⟩
  rw [show (2:ℚ)⁻¹^4 = 1/16 by norm_num]
  exact weighted115to118Low_accepted

theorem weighted119to124_bound {n : ℕ} (hn : 119 ≤ n) (hN : n ≤ 124) {p : ℝ} (hp : 17/10 ≤ p) :
    DegreeBound n p := by
  let e : Range := ⟨119,124,55,13/4,2342/1000⟩
  apply degreeBound_of_atlasWith (Weighted.accepts register) (Weighted.normalized Weighted.fine_supports) e
    (.split 4 weighted119to124High weighted119to124HighTree (.low weighted119to124Low weighted119to124LowTree))
    _ (by decide +kernel) hn hN hp
  refine ⟨by decide,by decide +kernel,weighted119to124High_accepted,by decide +kernel,?_⟩
  rw [show (2:ℚ)⁻¹^4 = 1/16 by norm_num]
  exact weighted119to124Low_accepted

theorem degrees110to179_bound {n : ℕ} (hn : 110 ≤ n) (hN : n ≤ 179) {p : ℝ} (hp : 17/10 ≤ p) :
    DegreeBound n p := by
  by_cases h : 125 ≤ n
  · exact degrees125to179_bound h hN hp
  by_cases j : 119 ≤ n
  · exact weighted119to124_bound j (by omega) hp
  by_cases k : 115 ≤ n
  · exact weighted115to118_bound k (by omega) hp
  by_cases l : 112 ≤ n
  · exact weighted112to114_bound l (by omega) hp
  exact weighted110to111_bound hn (by omega) hp

end Borcea.FiniteExclusions.SharpLog
