import Borcea.SeventeenFineAtlas
import Borcea.SeventeenFine161
import Borcea.SeventeenFine125
import Borcea.SeventeenFine133
import Borcea.SeventeenFine145

namespace Borcea.FiniteExclusions.SharpLog
open BorceaVariance FiniteCells

theorem fine125to132_bound {n : ℕ} (hn : 125 ≤ n) (hN : n ≤ 132) {p : ℝ} (hp : 17/10 ≤ p) :
    DegreeBound n p := by
  let e : Range := ⟨125,132,56,13/4,2368/1000⟩
  apply degreeBound_of_atlas e
    (.split 4 fine125to132High fine125to132HighTree (.low fine125to132Low fine125to132LowTree))
    _ (by decide +kernel) hn hN hp
  refine ⟨by decide,by decide +kernel,fine125to132High_accepted,by decide +kernel,?_⟩
  rw [show (2:ℚ)⁻¹^4 = 1/16 by norm_num]
  exact fine125to132Low_accepted

theorem fine133to144_bound {n : ℕ} (hn : 133 ≤ n) (hN : n ≤ 144) {p : ℝ} (hp : 17/10 ≤ p) :
    DegreeBound n p := by
  let e : Range := ⟨133,144,56,13/4,2404/1000⟩
  apply degreeBound_of_atlas e
    (.split 4 fine133to144High fine133to144HighTree (.low fine133to144Low fine133to144LowTree))
    _ (by decide +kernel) hn hN hp
  refine ⟨by decide,by decide +kernel,fine133to144High_accepted,by decide +kernel,?_⟩
  rw [show (2:ℚ)⁻¹^4 = 1/16 by norm_num]
  exact fine133to144Low_accepted

theorem fine145to160_bound {n : ℕ} (hn : 145 ≤ n) (hN : n ≤ 160) {p : ℝ} (hp : 17/10 ≤ p) :
    DegreeBound n p := by
  let e : Range := ⟨145,160,57,63/20,2449/1000⟩
  apply degreeBound_of_atlas e
    (.split 4 fine145to160High fine145to160HighTree (.low fine145to160Low fine145to160LowTree))
    _ (by decide +kernel) hn hN hp
  refine ⟨by decide,by decide +kernel,fine145to160High_accepted,by decide +kernel,?_⟩
  rw [show (2:ℚ)⁻¹^4 = 1/16 by norm_num]
  exact fine145to160Low_accepted

theorem fine161to179_bound {n : ℕ} (hn : 161 ≤ n) (hN : n ≤ 179) {p : ℝ} (hp : 17/10 ≤ p) :
    DegreeBound n p := by
  let e : Range := ⟨161,179,59,63/20,2498/1000⟩
  apply degreeBound_of_atlas e
    (.split 4 fine161to179High fine161to179HighTree (.low fine161to179Low fine161to179LowTree))
    _ (by decide +kernel) hn hN hp
  refine ⟨by decide,by decide +kernel,fine161to179High_accepted,by decide +kernel,?_⟩
  rw [show (2:ℚ)⁻¹^4 = 1/16 by norm_num]
  exact fine161to179Low_accepted

/-- The marked inequality at every exponent at least 17/10 for degrees 125 to 179. -/
theorem degrees125to179_bound {n : ℕ} (hn : 125 ≤ n) (hN : n ≤ 179) {p : ℝ} (hp : 17/10 ≤ p) :
    DegreeBound n p := by
  by_cases h : 161 ≤ n
  · exact fine161to179_bound h hN hp
  by_cases k : 145 ≤ n
  · exact fine145to160_bound k (by omega) hp
  by_cases i : 133 ≤ n
  · exact fine133to144_bound i (by omega) hp
  exact fine125to132_bound hn (by omega) hp

end Borcea.FiniteExclusions.SharpLog
