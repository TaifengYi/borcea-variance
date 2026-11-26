import Borcea.LowDegreeScalarExtended

namespace Borcea.LowDegreeCover
open BorceaVariance FiniteCells FiniteExclusions

/-- The phase and coefficient rejections accept the signed bound obtained from
the ordinary/critical refinement path. -/
def signedLeaf (m : ℕ) (c : Cell) (code N : ℕ) (U V J logS R : ℚ) : Bool :=
  let b := c.box
  let H := phaseFloor b V R
  match code with
  | 7 | 8 => decide (b.rh<R)
  | 9 => decide (0≤b.al ∧ 0≤b.rl ∧ 1<H)
  | 11 => decide (0≤b.al ∧ 0≤b.rl ∧ coefficientAt m b c.m.hi V H<1)
  | 13 => let x := (N:ℚ)/64
          decide (0≤b.al ∧ 0≤b.rl ∧ 0≤b.sl ∧ N≤64 ∧ 1-H*x-b.betaAA*x*(1-x)<0)
  | 14 => decide (0≤b.al ∧ 0≤b.rl) && ProjectedQuadrature.rejects m N b c.m.hi V H
  | 16 => decide (0≤b.al ∧ 0≤b.rl) && b.rejectsSignedCoefficient m c.m.hi V H
  | 20 => logReject ⟨3⟩ c J logS
  | _ => extendedLeaf m c code N U V J logS

theorem signedLeaf_sound {m : ℕ} (hm : 3≤m) (w : Configuration m) (c : Cell)
    (code N : ℕ) (hw : w.inCell c) {U V J logS R : ℚ}
    (hmark : w.a^2≤(m:ℝ)*(U:ℝ)) (hV : secondMoment w.critical≤V) (hJ : w.meanLog≤J)
    (hR : (R:ℝ)≤(mean w.q).re) : signedLeaf m c code N U V J logS R=false := by
  have h0 : 0<m := by omega
  have hb := Cell.box_contains hw
  have hr := hR.trans ((Complex.re_le_norm _).trans hb.2.2.2.1)
  have hH := phaseFloor_sound h0 w c hw hV hR
  dsimp only [signedLeaf]
  split
  · exact decide_eq_false fun h => (not_lt_of_ge hr) (by exact_mod_cast h)
  · exact decide_eq_false fun h => (not_lt_of_ge hr) (by exact_mod_cast h)
  · apply decide_eq_false
    rintro ⟨hal,hrl,hh⟩
    have pos := beta_nonneg h0 w.q w.a 1
    simp only [beta,one_pow,mul_one] at pos
    have ht := hH hal hrl
    have hlt : (1:ℝ)<phaseFloor c.box V R := by exact_mod_cast hh
    linarith only [pos,ht,hlt]
  · apply decide_eq_false
    rintro ⟨ha,hq,h⟩
    exact (not_lt_of_ge (coefficientAt_sound (by omega) w c hw hV (hH ha hq) ha hq)) h
  · apply decide_eq_false
    rintro ⟨ha,hq,hs,hn,h⟩
    have hAA : (c.box.betaAA:ℝ)≤w.a^2*secondMoment w.q := by
      unfold Box.betaAA
      push_cast
      exact mul_le_mul (pow_le_pow_left₀ (Rat.cast_nonneg.mpr ha) hb.1 2)
        hb.2.2.2.2.1 (Rat.cast_nonneg.mpr hs) (sq_nonneg _)
    have hx : (N:ℝ)/64≤1 := (div_le_one (by norm_num)).mpr (by exact_mod_cast hn)
    have pos := w.beta_upper_nonneg h0 (hH ha hq) hAA (by positivity : 0≤(N:ℝ)/64) hx
    have lt := (Rat.cast_lt (K:=ℝ)).mpr h
    push_cast at lt
    exact (not_lt_of_ge pos) lt
  · by_cases ok : 0≤c.box.al ∧ 0≤c.box.rl
    · simpa [ok] using ProjectedQuadrature.sound hm w c hw hV (hH ok.1 ok.2) N
    · simp [ok]
  · by_cases ok : 0≤c.box.al ∧ 0≤c.box.rl
    · simpa [ok] using signed_coefficient_box_sound (by omega) w.z w.mark w.atMark w.simple
        w.critical w.enumeration w.centered w.far hb hw.2.2.2.2 hV (hH ok.1 ok.2)
    · simp [ok]
  · exact logReject_sound h0 w _ c hw _ _ hJ
  · exact extendedLeaf_sound hm w c _ N hw hmark hV hJ

end Borcea.LowDegreeCover
