import Borcea.EndpointInnerRatioJoin
namespace Borcea.InnerRatioGrid
open FiniteCells

def Covered (L : ℚ) (b : Row) : Prop := ∀ {ρ Y : ℝ}, b.ratio.Contains ρ → b.mass.Contains Y →
  ∃ d : Row, d.radius=b.radius ∧ d.ratio.Contains ρ ∧ d.mass.Contains Y ∧ price d L < allowance d

theorem Covered.ofWitness {L : ℚ} {b : Row} (w : Witness L b) : Covered L b := by
  obtain ⟨c,hc⟩ := w
  exact fun hr hy=>c.sound b hr hy hc

theorem Covered.join (L l A p P T V U : ℚ)
    (lower : Witness L ⟨⟨l,A⟩,⟨p,P⟩,⟨T,V⟩⟩) (upper : Witness L ⟨⟨l,A⟩,⟨p,P⟩,⟨V,U⟩⟩) :
    Covered L ⟨⟨l,A⟩,⟨p,P⟩,⟨T,U⟩⟩ := by
  intro ρ Y hr hy
  rcases le_total Y (V:ℝ) with h | h
  · exact Covered.ofWitness lower hr ⟨hy.1,h⟩
  · exact Covered.ofWitness upper hr ⟨h,hy.2⟩

end Borcea.InnerRatioGrid
