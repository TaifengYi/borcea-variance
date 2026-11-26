import Borcea.LowDegreeScalarChecker
import Borcea.LowDegreeInverseBeta
import Borcea.LowDegreeQuadrature
import Borcea.SexticFastQuadrature

namespace Borcea.LowDegreeCover
open BorceaVariance FiniteCells FiniteExclusions

/-- The additional leaf tests used by the scalar sextic cover. Its signed
phase estimate and variance cap are the same ones as in the coefficient test. -/
def extendedLeaf (m : ℕ) (c : Cell) (code N : ℕ) (U V J logS : ℚ) : Bool :=
  let b := c.box
  let H := phaseFloor b V (realFloor b V J)
  match code with
  | 2 => decide (b.ah^2+V<1 ∨ b.sh*(b.ah^2+V)<1)
  | 13 =>
    let x := (N:ℚ)/64
    decide (0≤b.al ∧ 0≤b.rl ∧ 0≤b.sl ∧ N≤64 ∧ 1-H*x-b.betaAA*x*(1-x)<0)
  | 14 => decide (0≤b.al ∧ 0≤b.rl) &&
    if m=5 then SexticQuadrature.fastRejects N b c.m.hi V H
    else ProjectedQuadrature.rejects m N b c.m.hi V H
  | _ => scalarLeaf m c code U V J logS

theorem extendedLeaf_sound {m : ℕ} (hm : 3≤m) (w : Configuration m) (c : Cell)
    (code N : ℕ) (hw : w.inCell c) {U V J logS : ℚ}
    (hmark : w.a^2 ≤ (m:ℝ)*(U:ℝ)) (hV : secondMoment w.critical ≤ V) (hJ : w.meanLog ≤ J) :
    extendedLeaf m c code N U V J logS = false := by
  have hm0 : 0<m := by omega
  have hr := realFloor_sound hm0 w c hw hV hJ
  dsimp only [extendedLeaf]
  split
  · apply decide_eq_false
    have ⟨h1,h2⟩ := w.inverse_radius hm0 c hw hV
    rintro (h|h)
    · exact (not_lt_of_ge h1) (by exact_mod_cast h)
    · exact (not_lt_of_ge h2) (by exact_mod_cast h)
  · apply decide_eq_false
    rintro ⟨hal,hrl,hsl,hN,hlt⟩
    have hb := Cell.box_contains hw
    have hAA : (c.box.betaAA:ℝ)≤ w.a^2*secondMoment w.q := by
      unfold Box.betaAA
      push_cast
      exact mul_le_mul (pow_le_pow_left₀ (Rat.cast_nonneg.mpr hal) hb.1 2)
        hb.2.2.2.2.1 (Rat.cast_nonneg.mpr hsl) (sq_nonneg _)
    have hm64 : (N:ℝ)≤64 := by exact_mod_cast hN
    have hx : (N:ℝ)/64≤1 := (div_le_one (by norm_num)).mpr hm64
    have hp := w.beta_upper_nonneg hm0 (phaseFloor_sound hm0 w c hw hV hr hal hrl) hAA
      (by positivity : 0≤(N:ℝ)/64) hx
    have hlt' := (Rat.cast_lt (K:=ℝ)).mpr hlt
    push_cast at hlt'
    exact (not_lt_of_ge hp) hlt'
  · by_cases ok : 0≤c.box.al ∧ 0≤c.box.rl
    · have hH := phaseFloor_sound hm0 w c hw hV hr ok.1 ok.2
      by_cases heq : m=5
      · subst m
        simpa [ok] using SexticQuadrature.fast_sound w c hw hV hH N
      · simpa [ok,heq] using ProjectedQuadrature.sound hm w c hw hV hH N
    · simp [ok]
  · exact scalarLeaf_sound hm w c _ hw hmark hV hJ

end Borcea.LowDegreeCover
