import Borcea.LowDegreeLogBounds
import Borcea.FiniteBetaBox
import Borcea.Sextic1710Signed

namespace Borcea.LowDegreeCover

open BorceaVariance FiniteCells FiniteExclusions

def realFloor (b : Box) (V J : ℚ) : ℚ := b.al-(b.ah^2+V-1)/12-11*J/6

theorem realFloor_sound {m : ℕ} (hm : 0<m) (w : Configuration m) (c : Cell)
    (hc : w.inCell c) {V J : ℚ} (hV : secondMoment w.critical ≤ V) (hJ : w.meanLog ≤ J) :
    (realFloor c.box V J : ℝ) ≤ (mean w.q).re := by
  have h := critical_log_real hm w.a w.critical w.centered (fun j => (w.far j).le) hV hJ
  change w.a-(w.a^2+(V:ℝ)-1)/12-11/6*(J:ℝ) ≤ (mean w.q).re at h
  have hb := Cell.box_contains hc
  have hs := pow_le_pow_left₀ w.nonneg hb.2.1 2
  unfold realFloor
  push_cast
  linarith only [h,hs,hb.1]

def phaseFloor (b : Box) (V R : ℚ) : ℚ :=
  max (b.betaH V) (2*min (b.al*R) (b.ah*R)-b.ah^2*b.sh)

theorem phaseFloor_sound {m : ℕ} (hm : 0<m) (w : Configuration m) (c : Cell)
    (hc : w.inCell c) {V R : ℚ} (hV : secondMoment w.critical ≤ V) (hr : (R:ℝ) ≤ (mean w.q).re)
    (hal : 0≤c.box.al) (hrl : 0≤c.box.rl) :
    (phaseFloor c.box V R : ℝ) ≤ 2*w.a*(mean w.q).re-w.a^2*secondMoment w.q := by
  have hb := Cell.box_contains hc
  obtain ⟨la,ua,lr,ur,ls,us⟩ := hb
  have halR : 0≤(c.box.al:ℝ) := by exact_mod_cast hal
  have hrlR : 0≤(c.box.rl:ℝ) := by exact_mod_cast hrl
  have rsq := pow_le_pow_left₀ hrlR lr 2
  have asq := pow_le_pow_left₀ w.nonneg ua 2
  have var := centeredVariance_nonneg hm w.q
  have sv := QuadraticTangZhang.secondMoment_nonneg w.q
  have vv := (QuadraticTangZhang.secondMoment_nonneg w.critical).trans hV
  have he := reciprocal_moment_endpoint hm w.a w.critical w.centered
    (fun j => norm_pos_iff.mp (zero_lt_one.trans (w.far j))) hV
  change beta w.a (mean w.q) (secondMoment w.q) 1 ≤ (w.a^2+(V:ℝ))*centeredVariance w.q at he
  simp only [beta,one_pow,mul_one] at he
  have hp := mul_le_mul (add_le_add_right asq (V:ℝ)) (sub_le_sub us rsq) var (by positivity)
  have hrad := reciprocal_moment_A hm w.a w.critical w.centered w.far hV
  have hmin : min ((1-(V:ℝ))*(1-(c.box.sh:ℝ))) ((1-(V:ℝ))*(1-(c.box.sl:ℝ))) ≤
      (1-(V:ℝ))*(1-secondMoment w.q) := by
    rcases le_total (0:ℝ) (1-(V:ℝ)) with h | h
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (sub_le_sub_left us 1) h)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left (sub_le_sub_left ls 1) h)
  have hprod : min ((c.box.al:ℝ)*(R:ℝ)) ((c.box.ah:ℝ)*(R:ℝ)) ≤ w.a*(mean w.q).re := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hr w.nonneg)
    rcases le_total (0:ℝ) (R:ℝ) with h | h
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right la h)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right ua h)
  have haT := mul_le_mul asq us sv (sq_nonneg _)
  simp only [phaseFloor,Box.betaH,Rat.cast_max,Rat.cast_min,Rat.cast_add,Rat.cast_mul,
    Rat.cast_sub,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat,max_le_iff]
  change ‖mean w.q‖^2+_ ≤ _ at hrad
  dsimp [centeredVariance] at he var
  exact ⟨⟨(add_le_add rsq hmin).trans hrad,by linarith only [he,hp]⟩,
    by linarith only [hprod,haT]⟩

def coefficientAt (m : ℕ) (b : Box) (M V H : ℚ) : ℚ :=
  coefficientScore m b.ah b.rh b.sh M (b.sh-b.rl^2) (upperRoot (SignedCoefficient.endpointSquare b V H))

theorem coefficientAt_sound {m : ℕ} (hm : 2≤m) (w : Configuration m) (c : Cell)
    (hc : w.inCell c) {V H : ℚ} (hV : secondMoment w.critical ≤ V)
    (hH : (H:ℝ) ≤ 2*w.a*(mean w.q).re-w.a^2*secondMoment w.q) (hal : 0≤c.box.al) (hrl : 0≤c.box.rl) :
    1 ≤ coefficientAt m c.box c.m.hi V H := by
  have hb := Cell.box_contains hc
  have hrl' : 0≤(c.box.rl:ℝ) := by exact_mod_cast hrl
  have hEnd := SignedCoefficient.endpoint_bound (by omega : 0<m) w.a w.critical w.centered
    (fun j => norm_pos_iff.mp (zero_lt_one.trans (w.far j))) c.box V H (by exact_mod_cast hal) hrl' hb hV hH
  have hv : centeredVariance w.q ≤ ((c.box.sh-c.box.rl^2:ℚ):ℝ) := by
    push_cast
    exact sub_le_sub hb.2.2.2.2.2 (pow_le_pow_left₀ hrl' hb.2.2.1 2)
  exact physical_coefficientScore hm w.z w.mark w.nonneg w.atMark w.simple w.critical w.enumeration
    _ _ _ _ _ _ hb.2.1 hb.2.2.2.1 hb.2.2.2.2.2 hc.2.2.2.2 hv (SignedCoefficient.norm_le_upperRoot hEnd)

end Borcea.LowDegreeCover
