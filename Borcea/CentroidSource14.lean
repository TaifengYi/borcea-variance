import Borcea.LowDegreeQuadrature
import Borcea.FiniteBetaBox

namespace Borcea.FiniteExclusions.Source14
open BorceaVariance FiniteCells Certificate MeasureTheory LowDegreeCover.ProjectedQuadrature

/-- Native four-profile quadrature with an arbitrary certified endpoint
factor cap. The cap and the quadratic curvature can come from separate
moment and logarithmic trace bounds. -/
def value (m N : ℕ) (b : Box) (M H K : ℚ) : ℚ :=
  K^m+((m:ℚ)/(m+1))*M*b.rh*(upperRoot b.sh)^m+
    b.ah^2*∑ j∈Finset.range N, segment m b.sh H b.betaAA K b.ah (grid N j) (grid N (j+1))

theorem necessary {m N : ℕ} (hm : 3≤m) (hN : 0<N) (w : LowDegreeCover.Configuration m)
    (b : Box) (M H K : ℚ) (hw : b.Contains w.a ‖mean w.q‖ (secondMoment w.q))
    (hM : ∏j, ‖w.z j‖≤(M:ℝ)) (bal : 0≤b.al) (bsl : 0≤b.sl)
    (hH : (H:ℝ)≤2*w.a*(mean w.q).re-w.a^2*secondMoment w.q)
    (hK : factorMean w.q w.a 1≤(K:ℝ)) : 1≤(value m N b M H K:ℝ) := by
  let c : Cell := ⟨⟨b.al,b.ah⟩,⟨b.rl,b.rh⟩,⟨b.sl,b.sh⟩,⟨0,M⟩⟩
  have hcell : w.inCell c := by
    simp only [LowDegreeCover.Configuration.inCell,Cell.Contains,FiniteCells.Interval.Contains,c,Rat.cast_zero]
    exact ⟨⟨hw.1,hw.2.1⟩,⟨hw.2.2.1,hw.2.2.2.1⟩,⟨hw.2.2.2.2.1,hw.2.2.2.2.2⟩,
      (show (0:ℝ)≤∏j,‖w.z j‖ by positivity),hM⟩
  have h0 : 0<m := by omega
  have hs0 := QuadraticTangZhang.secondMoment_nonneg w.q
  have ha0 : 0≤(b.al:ℝ) := by exact_mod_cast bal
  have hslo : 0≤(b.sl:ℝ) := by exact_mod_cast bsl
  have hA := mul_le_mul (pow_le_pow_left₀ ha0 hw.1 2) hw.2.2.2.2.1 hslo (sq_nonneg w.a)
  have hunit j : ‖w.q j‖≤1 := (reciprocal_norm_lt_one w.a w.critical w.far j).le
  let f := fun t : ℝ => t*directMajorant w.q w.a t
  have cont : Continuous f := by dsimp [f,directMajorant]; fun_prop
  have good := grid_sound hN
  have ok := meshCheck_sound good
  let I : ℚ := ∑ j∈Finset.range N,segment m b.sh H b.betaAA K b.ah (grid N j) (grid N (j+1))
  have bound : (∫ t in (0:ℝ)..1, f t)≤(I:ℝ) := by
    apply sum_segment_upper_bounds good cont.continuousOn
    intro j hj
    exact segment_sound hm w.q hunit w.a w.nonneg hw.2.1 hw.2.2.2.2.2 (mul_nonneg (sq_nonneg _) bsl)
      (by exact_mod_cast hA) hH hK (ok.2.2.1 j (by omega)).1 (ok.2.2.2 j hj) (ok.2.2.1 (j+1) (by omega)).2
  have conclusion := LowDegreeCover.ProjectedQuadrature.necessary h0 w c hcell hK bound
  simpa only [value,c,Cell.box,I,mul_assoc] using conclusion

end Borcea.FiniteExclusions.Source14
