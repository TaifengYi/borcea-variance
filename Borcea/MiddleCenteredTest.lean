import Borcea.SeventeenFiniteClosurePhysical
import Borcea.LowDegreeCoverPhysical
import Borcea.SeventeenFiniteClosureChecker

namespace Borcea.LowDegreeCover.MiddlePanels
open BorceaVariance FiniteExclusions CentroidCover

private theorem center_impossible {m : ℕ} (hm : 2≤m) (w : Configuration m) (b : Box)
    (hb : b.Contains w.a ‖mean w.q‖ (secondMoment w.q))
    {V v B d : ℚ} (hv : secondMoment w.critical≤(V:ℝ))
    (hw : centeredVariance w.q≤(v:ℝ))
    (b0 : 0≤B) (d0 : 0≤d) (d1 : d<1) (y : B/(1-d)<1)
    (s1 : V*v≤d^2) (s2 : b.ah^2*v≤B^2)
    (num : 2*V*d^(m-1)+2*b.ah^3/(((m:ℚ)-1)*(1-d)^3*(1-B/(1-d))^2)<1) : False := by
  have m0 : 0<m := by omega
  have feas := feasible_of_critical_family m0 w.a w.nonneg w.critical w.centered (fun j=>(w.far j).le) hv
  have hs : secondMoment w.q<1 := secondMoment_reciprocal_lt_one m0 w.a w.critical w.far
  have hr : ‖mean w.q‖<1 := by
    have hh : ‖mean w.q‖^2 ≤ secondMoment w.q := feas.mean_square
    nlinarith only [hh,hs,sq_nonneg (‖mean w.q‖-1)]
  have hδ := reciprocal_moment_B m0 w.a w.critical w.centered
    (fun j=>norm_pos_iff.mp (zero_lt_one.trans (w.far j))) hv
  exact centered_coefficient_exclusion (A:=(b.ah:ℝ)) (V:=(V:ℝ)) (w:=(v:ℝ))
    (b:=(B:ℝ)) (d:=(d:ℝ)) hm w.z w.mark w.nonneg w.atMark w.simple
    w.critical w.enumeration w.product_le hb.2.1 ((QuadraticTangZhang.secondMoment_nonneg _).trans hv)
    (Rat.cast_nonneg.mpr b0) (Rat.cast_nonneg.mpr d0) (by exact_mod_cast d1)
    (by exact_mod_cast y) (by exact_mod_cast s1) (by exact_mod_cast s2)
    (by exact_mod_cast num) hs.le hr hw hδ

theorem center_excludes {m : ℕ} (hm : 2≤m) (w : Configuration m) (b : Box)
    (hb : b.Contains w.a ‖mean w.q‖ (secondMoment w.q))
    {V : ℚ} (hv : secondMoment w.critical≤(V:ℝ))
    (ok : centerTest ⟨m,m,V,0⟩ b=true) : False := by
  let v := b.sh-b.rl^2
  let B := upperRoot (b.ah^2*v)
  let d := upperRoot (V*v)
  obtain ⟨rl,one,y,num⟩ := of_decide_eq_true ok
  have hw : centeredVariance w.q≤(v:ℝ) := by
    dsimp [v,centeredVariance]
    push_cast
    exact sub_le_sub hb.2.2.2.2.2 (pow_le_pow_left₀ (Rat.cast_nonneg.mpr rl) hb.2.2.1 _)
  exact center_impossible (B:=B) (d:=d) hm w b hb hv hw (upperRoot_spec _).1 (upperRoot_spec _).1
    one y (upperRoot_spec _).2 (upperRoot_spec _).2 num

end Borcea.LowDegreeCover.MiddlePanels