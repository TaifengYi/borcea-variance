import Borcea.FiniteCells148
import Borcea.FiniteCellsDirectTable
import Borcea.FiniteDirectBox
import Borcea.FiniteOuterPrimitive

namespace Borcea.FiniteCells

open FiniteExclusions BorceaVariance

def remaining148DirectOn (tree : Tree) : List Cell :=
  (remaining148On tree).filter (fun c => !directReject c)

abbrev remaining148Direct := remaining148DirectOn degree148Tree

/-- Include the exact direct-primitive comparison on all ten certified
rectangles. The remaining list is the complete residual of this replay. -/
theorem degree148_direct_remainder (z : Fin 148 → ℂ) (i : Fin 148) (a : ℝ)
    (ha : 0 ≤ a) (hi : z i = (a:ℂ)) (hc : ∑ j, z j = 0)
    (hp : variance (33/20) z < 1)
    (hf : ∀ w, (rootPoly z).derivative.eval w = 0 → 1 ≤ dist (z i) w)
    (tree : Tree := degree148Tree) :
    ∃ ζ : Fin 147 → ℂ, ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots ∧
      ∃ c ∈ remaining148DirectOn tree, c.Contains a ‖mean (reciprocalFamily a ζ)‖
        (secondMoment (reciprocalFamily a ζ)) ‖(rootPoly z).eval 0‖ := by
  obtain ⟨d,hcost⟩ := cost_center148 hp
  have ha5 := outer_mark_lt_five (m := 147) (by decide) (by decide) z i a hi d hc
    (by simpa [dist_eq_norm] using hcost) hf
  obtain ⟨ζ,hζ,hr,c,hmem,hc'⟩ := degree148_remainder z i a ha ha5.le hi hc hp hf tree
  have hM : ∏ j, ‖z j‖ ≤ 1 := by
    simpa [rootPoly,Polynomial.eval_prod] using (strict_centroid_product_33_20 z d hc hcost).le
  have hkeep := directReject_sound c hc' (by
    intro t ht hA hS
    obtain ⟨hs,hk0,hk,hg,hl⟩ := rectangle_valid t ht
    have h := physical_direct148 z i a ha hi d hc hcost.le hf ζ hζ t.a 1 t.s 1 t.k hA hr hS
      (by exact_mod_cast hs) hM (by exact_mod_cast hk0) (by exact_mod_cast hk) (by exact_mod_cast hg)
    have hbad : (t.k:ℝ)^147+(t.s:ℝ)^73+(t.a:ℝ)^2*t.s/(148*(1-(t.k:ℝ)-t.k/146)^2) < 1 :=
      by exact_mod_cast hl
    norm_num only [one_mul] at h
    exact hbad.not_ge h)
  exact ⟨ζ,hζ,c,List.mem_filter.mpr ⟨hmem,by simp [hkeep]⟩,hc'⟩

end Borcea.FiniteCells
