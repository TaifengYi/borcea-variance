import Borcea.EndpointInnerLowRegion
import Borcea.EndpointInnerStageSection

namespace Borcea.InnerRadial
open InnerSignedAnnulus InnerSignedAnnulus.High InnerRatioGrid

theorem block_step {b : Row} {S L : ℚ} {N off len v w : ℕ}
    (h : prefixAmount b S L N off≤v) (k : sectionAmount b S L N off len≤w) :
    prefixAmount b S L N (off+len)≤v+w := by
  rw [prefix_add_section]
  exact Nat.add_le_add h k

theorem low_block_row (g : Region) (S L limit t : ℚ) (e N J total : ℕ)
    (sm : MomentOK g S t e)
    (num : let b := g.window S
      0<N ∧ J≤N ∧ 0<S ∧ 0<b.mass.lo ∧ 0<b.ratio.lo ∧ 1<b.degree.lo ∧ b.radius.hi<1 ∧
      L<1024 ∧ (FockArithmetic.expUp L*g.det.hi)^2≤b.degree.lo ∧ limit+(total:ℚ)/1000000<1)
    (sum : prefixAmount (g.window S).row S L N J ≤ total)
    (terminalCheck : LowEnd (g.window S) (node N J) limit g.det ⟨0,1⟩) : Valid g := by
  refine @low_region_row g S L limit t e N J sm ?_ terminalCheck
  obtain ⟨a,b,c,d,f,h,i,j,k,p⟩ := num
  have cs : (prefixAmount (g.window S).row S L N J : ℚ) ≤ (total:ℚ) := by exact_mod_cast sum
  exact ⟨a,b,c,d,f,h,i,j,k,lt_of_le_of_lt (add_le_add (le_refl limit)
    (div_le_div_of_nonneg_right cs (by norm_num : (0:ℚ)≤1000000))) p⟩

end Borcea.InnerRadial
