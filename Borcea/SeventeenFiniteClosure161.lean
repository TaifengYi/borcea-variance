import Borcea.SeventeenFiniteClosure179
import Borcea.SeventeenFiniteClosurePair176to178
import Borcea.SeventeenFiniteClosurePair173to175
import Borcea.SeventeenFiniteClosurePair171to172
import Borcea.SeventeenFiniteClosurePair169to170
import Borcea.SeventeenFiniteClosurePair168to168
import Borcea.SeventeenFiniteClosurePair167to167
import Borcea.SeventeenFiniteClosurePair166to166
import Borcea.SeventeenFiniteClosurePair165to165
import Borcea.SeventeenFiniteClosurePair164to164
import Borcea.SeventeenFiniteClosurePair163to163
import Borcea.SeventeenFiniteClosurePair162to162
import Borcea.SeventeenFiniteClosurePair161to161

namespace Borcea.FiniteExclusions.CentroidCover
open BorceaVariance

theorem degree176to178_bound {n : ℕ} (hn : 176 ≤ n) (hN : n ≤ 178) {p : ℝ} (hp : 17/10 ≤ p) :
    DegreeBound n p := by
  apply degreeBound_of_valid_pair degrees176to178Low degrees176to178High
    degrees176to178LowTree degrees176to178HighTree 5 176 178 (2496/1000)
    (by decide +kernel) _ degrees176to178High_accepted hn hN hp
  rw [show (2:ℚ)⁻¹^5 = 1/32 by norm_num]
  exact degrees176to178Low_accepted

theorem degree173to175_bound {n : ℕ} (hn : 173 ≤ n) (hN : n ≤ 175) {p : ℝ} (hp : 17/10 ≤ p) :
    DegreeBound n p := by
  apply degreeBound_of_valid_pair degrees173to175Low degrees173to175High
    degrees173to175LowTree degrees173to175HighTree 5 173 175 (2488/1000)
    (by decide +kernel) _ degrees173to175High_accepted hn hN hp
  rw [show (2:ℚ)⁻¹^5 = 1/32 by norm_num]
  exact degrees173to175Low_accepted

theorem degree171to172_bound {n : ℕ} (hn : 171 ≤ n) (hN : n ≤ 172) {p : ℝ} (hp : 17/10 ≤ p) :
    DegreeBound n p := by
  apply degreeBound_of_valid_pair degrees171to172Low degrees171to172High
    degrees171to172LowTree degrees171to172HighTree 4 171 172 (2481/1000)
    (by decide +kernel) _ degrees171to172High_accepted hn hN hp
  rw [show (2:ℚ)⁻¹^4 = 1/16 by norm_num]
  exact degrees171to172Low_accepted

theorem degree169to170_bound {n : ℕ} (hn : 169 ≤ n) (hN : n ≤ 170) {p : ℝ} (hp : 17/10 ≤ p) :
    DegreeBound n p := by
  apply degreeBound_of_valid_pair degrees169to170Low degrees169to170High
    degrees169to170LowTree degrees169to170HighTree 4 169 170 (2476/1000)
    (by decide +kernel) _ degrees169to170High_accepted hn hN hp
  rw [show (2:ℚ)⁻¹^4 = 1/16 by norm_num]
  exact degrees169to170Low_accepted

theorem degree168to168_bound {n : ℕ} (hn : 168 ≤ n) (hN : n ≤ 168) {p : ℝ} (hp : 17/10 ≤ p) :
    DegreeBound n p := by
  apply degreeBound_of_valid_pair degrees168to168Low degrees168to168High
    degrees168to168LowTree degrees168to168HighTree 4 168 168 (2471/1000)
    (by decide +kernel) _ degrees168to168High_accepted hn hN hp
  rw [show (2:ℚ)⁻¹^4 = 1/16 by norm_num]
  exact degrees168to168Low_accepted

theorem degree167to167_bound {n : ℕ} (hn : 167 ≤ n) (hN : n ≤ 167) {p : ℝ} (hp : 17/10 ≤ p) :
    DegreeBound n p := by
  apply degreeBound_of_valid_pair degrees167to167Low degrees167to167High
    degrees167to167LowTree degrees167to167HighTree 4 167 167 (2468/1000)
    (by decide +kernel) _ degrees167to167High_accepted hn hN hp
  rw [show (2:ℚ)⁻¹^4 = 1/16 by norm_num]
  exact degrees167to167Low_accepted

theorem degree166to166_bound {n : ℕ} (hn : 166 ≤ n) (hN : n ≤ 166) {p : ℝ} (hp : 17/10 ≤ p) :
    DegreeBound n p := by
  apply degreeBound_of_valid_pair degrees166to166Low degrees166to166High
    degrees166to166LowTree degrees166to166HighTree 4 166 166 (2465/1000)
    (by decide +kernel) _ degrees166to166High_accepted hn hN hp
  rw [show (2:ℚ)⁻¹^4 = 1/16 by norm_num]
  exact degrees166to166Low_accepted

theorem degree165to165_bound {n : ℕ} (hn : 165 ≤ n) (hN : n ≤ 165) {p : ℝ} (hp : 17/10 ≤ p) :
    DegreeBound n p := by
  apply degreeBound_of_valid_pair degrees165to165Low degrees165to165High
    degrees165to165LowTree degrees165to165HighTree 4 165 165 (2463/1000)
    (by decide +kernel) _ degrees165to165High_accepted hn hN hp
  rw [show (2:ℚ)⁻¹^4 = 1/16 by norm_num]
  exact degrees165to165Low_accepted

theorem degree164to164_bound {n : ℕ} (hn : 164 ≤ n) (hN : n ≤ 164) {p : ℝ} (hp : 17/10 ≤ p) :
    DegreeBound n p := by
  apply degreeBound_of_valid_pair degrees164to164Low degrees164to164High
    degrees164to164LowTree degrees164to164HighTree 4 164 164 (2460/1000)
    (by decide +kernel) _ degrees164to164High_accepted hn hN hp
  rw [show (2:ℚ)⁻¹^4 = 1/16 by norm_num]
  exact degrees164to164Low_accepted

theorem degree163to163_bound {n : ℕ} (hn : 163 ≤ n) (hN : n ≤ 163) {p : ℝ} (hp : 17/10 ≤ p) :
    DegreeBound n p := by
  apply degreeBound_of_valid_pair degrees163to163Low degrees163to163High
    degrees163to163LowTree degrees163to163HighTree 4 163 163 (2457/1000)
    (by decide +kernel) _ degrees163to163High_accepted hn hN hp
  rw [show (2:ℚ)⁻¹^4 = 1/16 by norm_num]
  exact degrees163to163Low_accepted

theorem degree162to162_bound {n : ℕ} (hn : 162 ≤ n) (hN : n ≤ 162) {p : ℝ} (hp : 17/10 ≤ p) :
    DegreeBound n p := by
  apply degreeBound_of_valid_pair degrees162to162Low degrees162to162High
    degrees162to162LowTree degrees162to162HighTree 4 162 162 (2455/1000)
    (by decide +kernel) _ degrees162to162High_accepted hn hN hp
  rw [show (2:ℚ)⁻¹^4 = 1/16 by norm_num]
  exact degrees162to162Low_accepted

theorem degree161to161_bound {n : ℕ} (hn : 161 ≤ n) (hN : n ≤ 161) {p : ℝ} (hp : 17/10 ≤ p) :
    DegreeBound n p := by
  apply degreeBound_of_valid_pair degrees161to161Low degrees161to161High
    degrees161to161LowTree degrees161to161HighTree 4 161 161 (2452/1000)
    (by decide +kernel) _ degrees161to161High_accepted hn hN hp
  rw [show (2:ℚ)⁻¹^4 = 1/16 by norm_num]
  exact degrees161to161Low_accepted

/-- All nineteen consecutive degrees handled by the dyadic product certificate. -/
theorem degrees161to179_bound {n : ℕ} (hn : 161≤n) (hN : n≤179) {p : ℝ} (hp : 17/10≤p) :
    DegreeBound n p := by
  by_cases h : n=179
  · exact h ▸ degree179_bound hp
  by_cases h176 : 176≤n
  · exact degree176to178_bound h176 (by omega) hp
  by_cases h173 : 173≤n
  · exact degree173to175_bound h173 (by omega) hp
  by_cases h171 : 171≤n
  · exact degree171to172_bound h171 (by omega) hp
  by_cases h169 : 169≤n
  · exact degree169to170_bound h169 (by omega) hp
  by_cases h168 : 168≤n
  · exact degree168to168_bound h168 (by omega) hp
  by_cases h167 : 167≤n
  · exact degree167to167_bound h167 (by omega) hp
  by_cases h166 : 166≤n
  · exact degree166to166_bound h166 (by omega) hp
  by_cases h165 : 165≤n
  · exact degree165to165_bound h165 (by omega) hp
  by_cases h164 : 164≤n
  · exact degree164to164_bound h164 (by omega) hp
  by_cases h163 : 163≤n
  · exact degree163to163_bound h163 (by omega) hp
  by_cases h162 : 162≤n
  · exact degree162to162_bound h162 (by omega) hp
  exact degree161to161_bound hn (by omega) hp

end Borcea.FiniteExclusions.CentroidCover
