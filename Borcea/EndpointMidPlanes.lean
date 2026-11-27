import Borcea.EndpointOuterShapeBoundary

namespace Borcea.EndpointShape.MidPlanes
open BorceaVariance MeasureTheory

/-- A support-plane cover for the quarter preceding the terminal half of the segment. -/
def Covered (r s A B l h : ℚ) : Prop :=
  ∀ a t : ℝ, (A:ℝ)≤a → a≤B → (l:ℝ)≤t → t≤h →
    ∃ (G : ℕ) (B' l' h' b β : ℚ), 0<G ∧ Accepted G B' l' h' b β ∧
      a≤B' ∧ (0:ℝ)≤l' ∧ (l':ℝ)≤t ∧ t≤h' ∧ (h':ℝ)≤1 ∧
      (b:ℝ)+(β:ℝ)/a≤ -(r:ℝ) ∧ (β:ℝ)/a≤s

theorem ofPlane {r s A B l h b β : ℚ} {G : ℕ}
    (hc : 0<G ∧ 0<A ∧ 0≤l ∧ h≤1 ∧ Accepted G B l h b β ∧
      b+β/A≤ -r ∧ β/A≤s) : Covered r s A B l h := by
  rintro a t ha hA hl hh
  obtain ⟨g,positive,lower,upper,check,rate,slope⟩ := hc
  have H := div_le_div_of_nonneg_left (Rat.cast_nonneg (K:=ℝ) |>.mpr check.2.1)
    (Rat.cast_pos (K:=ℝ) |>.mpr positive) ha
  refine ⟨G,B,l,h,b,β,g,check,hA,by exact_mod_cast lower,hl,hh,by exact_mod_cast upper,?_,?_⟩
  · have r := Rat.cast_le (K:=ℝ) |>.mpr rate
    push_cast at r
    linarith only [H,r]
  · have r := Rat.cast_le (K:=ℝ) |>.mpr slope
    push_cast at r
    exact H.trans r

theorem splitRadius {r s A M B l h : ℚ}
    (left : Covered r s A M l h) (right : Covered r s M B l h) : Covered r s A B l h := by
  intro a t ha hA hl hh
  rcases le_total a (M:ℝ) with h | h
  · exact left a t ha h hl hh
  · exact right a t h hA hl hh

theorem splitTime {r s A B l m h : ℚ}
    (left : Covered r s A B l m) (right : Covered r s A B m h) : Covered r s A B l h := by
  intro a t ha hA hl hh
  rcases le_total t (m:ℝ) with h | h
  · exact left a t ha hA hl h
  · exact right a t ha hA h hh


end Borcea.EndpointShape.MidPlanes

