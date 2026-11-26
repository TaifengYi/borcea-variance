import Borcea.SmallSupportChecks
import Borcea.LowDegreeRule17
import Borcea.LowDegreeEndpointDerivative
import Borcea.LowDegreeNear23

namespace Borcea.LowDegreeCover
open FiniteCells FiniteExclusions

def smallFiniteChecks {m : ℕ} (tbl : SmallTables (m+1)) (ord : OrdinaryTable (m+1))
    (crit : CriticalBank) (h : Hint) (c : Cell) : Bool :=
  if h.rule=23 ∧ 12<m then decide ((999999:ℚ)/1000000≤c.r.lo) else
    smallChecks tbl ord crit (rule17 m) (EndpointTerms.derivativeEnd m) h c

theorem SmallCovered.of_finiteChecks {m : ℕ} (hm : 7≤m+1) (hn : m+1≤23)
    (tbl : SmallTables (m+1)) (ord : OrdinaryTable (m+1)) (crit : CriticalBank)
    (tree : Tree) (c : Cell) (ok : checks (smallFiniteChecks tbl ord crit) tree c=true) : SmallCovered m c := by
  intro w hz hv hfloor center hc hw
  apply excludes _ tree ok hw
  intro h b pass within
  unfold smallFiniteChecks at pass
  split at pass
  · have hq : (999999:ℚ)/1000000≤b.r.lo := of_decide_eq_true pass
    have hr := (Rat.cast_le (K:=ℝ)).mpr hq
    push_cast at hr
    exact Near23.small_degree_near_uniform_impossible_23 (by omega) (by omega) w.z w.mark
      w.nonneg w.atMark w.simple w.critical w.enumeration w.centered w.far w.product_le
      (hr.trans within.2.1.1)
  · exact SmallCovered.of_checks (by omega) hn tbl ord crit (rule17 m)
      (fun w hz b hw hfloor {_ _} hU hV => rule17_sound hm w hz b hw hfloor hU hV)
      (EndpointTerms.derivativeEnd m) (fun w b hw hz center hc _ hI =>
        EndpointTerms.derivativeEnd_necessary hm hn w b hw hz center hc hI)
      (.leaf h.code) b pass w hz hv hfloor center hc within

end Borcea.LowDegreeCover
