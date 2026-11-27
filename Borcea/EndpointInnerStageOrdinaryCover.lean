import Borcea.EndpointInnerStageOrdinaryGrid

namespace Borcea.InnerSignedAnnulus
open FiniteCells InnerRatioGrid

def OrdinaryCovered (b : Row) (S L m₀ : ℚ) : Prop :=
  ∀X r : ℝ,b.mass.Contains X→b.ratio.Contains r→
  ∃d : Row,∃c : OrdinaryTrial,d.radius=b.radius ∧ d.mass.Contains X ∧ d.ratio.Contains r ∧
    0<d.mass.lo ∧ 0<d.ratio.lo ∧ ordinaryGood d S L m₀ c

theorem ordinarySingle (b : Row) (S L m₀ : ℚ) (c : OrdinaryTrial)
    (h : 0<b.mass.lo ∧ 0<b.ratio.lo ∧ ordinaryGood b S L m₀ c) : OrdinaryCovered b S L m₀ :=
  fun _ _ hx hr=>⟨b,c,rfl,hx,hr,h⟩

theorem ordinaryMass (R P : Interval) (l t u S L m₀ : ℚ)
    (left : OrdinaryCovered ⟨R,P,⟨l,t⟩⟩ S L m₀)
    (right : OrdinaryCovered ⟨R,P,⟨t,u⟩⟩ S L m₀) : OrdinaryCovered ⟨R,P,⟨l,u⟩⟩ S L m₀ := by
  intro X r hx hr
  rcases le_total X (t:ℝ) with h|h
  · exact left X r ⟨hx.1,h⟩ hr
  · exact right X r ⟨h,hx.2⟩ hr

theorem ordinaryRatio (R X : Interval) (l t u S L m₀ : ℚ)
    (left : OrdinaryCovered ⟨R,⟨l,t⟩,X⟩ S L m₀)
    (right : OrdinaryCovered ⟨R,⟨t,u⟩,X⟩ S L m₀) : OrdinaryCovered ⟨R,⟨l,u⟩,X⟩ S L m₀ := by
  intro x r hx hr
  rcases le_total r (t:ℝ) with h|h
  · exact left x r hx ⟨hr.1,h⟩
  · exact right x r hx ⟨h,hr.2⟩

end Borcea.InnerSignedAnnulus

