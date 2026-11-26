import Borcea.SmallFactorCap
import Borcea.CentroidSource14

namespace Borcea.LowDegreeCover
open BorceaVariance FiniteCells FiniteExclusions Certificate MeasureTheory ProjectedQuadrature

def smallRemainder (m N : ℕ) (b : FiniteExclusions.Box) (H K : ℚ) : ℚ :=
  ∑ j∈Finset.range N, segment m b.sh H b.betaAA K b.ah (grid N j) (grid N (j+1))

theorem smallRemainder_sound {m N : ℕ} (hm : 3≤m) (hN : 0<N) (w : Configuration m)
    (c : Cell) (hw : w.inCell c) {H K : ℚ} (al : 0≤c.box.al) (sl : 0≤c.box.sl)
    (hH : (H:ℝ)≤2*w.a*(mean w.q).re-w.a^2*secondMoment w.q) (hK : factorMean w.q w.a 1≤(K:ℝ)) :
    (∫ t in (0:ℝ)..1,t*directMajorant w.q w.a t) ≤ (smallRemainder m N c.box H K:ℝ) := by
  have hb := Cell.box_contains hw
  have ha0 : (0:ℝ)≤c.box.al := by exact_mod_cast al
  have hs0 : (0:ℝ)≤c.box.sl := by exact_mod_cast sl
  have A := mul_le_mul (pow_le_pow_left₀ ha0 hb.1 2) hb.2.2.2.2.1 hs0 (sq_nonneg w.a)
  have hunit j : ‖w.q j‖≤1 := (reciprocal_norm_lt_one w.a w.critical w.far j).le
  let f := fun t : ℝ => t*directMajorant w.q w.a t
  have cont : Continuous f := by dsimp [f,directMajorant]; fun_prop
  have mesh := grid_sound hN
  have ok := meshCheck_sound mesh
  apply sum_segment_upper_bounds mesh cont.continuousOn
  intro j hj
  exact segment_sound hm w.q hunit w.a w.nonneg hb.2.1 hb.2.2.2.2.2 (mul_nonneg (sq_nonneg _) sl)
    (by exact_mod_cast A) hH hK (ok.2.2.1 j (by omega)).1 (ok.2.2.2 j hj) (ok.2.2.1 (j+1) (by omega)).2

def smallQuadrature (m N : ℕ) (c : Cell) (V H f E : ℚ) : Bool :=
  let K := smallFactor m c.box V H f
  let R := smallRemainder m N c.box H K
  let regular := K^m+((m:ℚ)/(m+1))*(c.m.hi*c.box.rh*(upperRoot c.box.sh)^m)
  decide (0<N ∧ 0≤c.box.al ∧ 0≤c.box.sl ∧ min regular E+c.box.ah^2*R<1)

theorem smallQuadrature_sound {m : ℕ} (hm : 3≤m) (w : Configuration m)
    (hz : ∑ j,w.z j=0) (c : ℂ) (hc : ∑j,‖w.z j-c‖^(17/10:ℝ)≤(m+1:ℕ))
    (b : Cell) (hw : w.inCell b) (low : 1≤(∑ j,‖w.z j‖^2)/((m:ℝ)+1))
    {V H : ℚ} (hV : secondMoment w.critical≤(V:ℝ)) (hH : (H:ℝ)≤2*w.a*(mean w.q).re-w.a^2*secondMoment w.q)
    (N : ℕ) (f E : ℚ)
    (endpoint : ∀ I : ℚ, (∫t in (0:ℝ)..1,t*directMajorant w.q w.a t)≤(I:ℝ) →
      1≤(E:ℝ)+(b.box.ah:ℝ)^2*(I:ℝ)) : smallQuadrature m N b V H f E=false := by
  apply decide_eq_false
  rintro ⟨hN,al,sl,hit⟩
  let K := smallFactor m b.box V H f
  let I := smallRemainder m N b.box H K
  have hK := w.smallFactor_sound (by omega) hz c hc b hw al sl low hV hH f
  have hI := smallRemainder_sound hm hN w b hw al sl hH hK
  have h1 := ProjectedQuadrature.necessary (by omega) w b hw hK hI
  have h2 := endpoint I hI
  have bad := Rat.cast_lt (K:=ℝ) |>.mpr hit
  push_cast only [Rat.cast_add,Rat.cast_mul,Rat.cast_min,Rat.cast_pow,Rat.cast_one] at bad h1
  change (1:ℝ)≤_+_*(I:ℝ) at h1
  rw [min_def] at bad
  split at bad
  · exact bad.not_ge h1
  · exact bad.not_ge h2

end Borcea.LowDegreeCover
