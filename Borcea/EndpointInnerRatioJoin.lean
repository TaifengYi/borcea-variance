import Borcea.EndpointInnerRatioReplay

namespace Borcea.InnerRatioGrid

def Witness (L : ℚ) (b : Row) : Prop := ∃ c : Cover, c.check L b = true

theorem Witness.leaf (L : ℚ) (b : Row) (h : Cover.leaf.check L b = true) : Witness L b :=
  ⟨.leaf,h⟩

theorem Witness.ratio (L : ℚ) (b : Row) (h₁ : Witness L {b with ratio:=b.ratio.left})
    (h₂ : Witness L {b with ratio:=b.ratio.right}) : Witness L b := by
  obtain ⟨x,hx⟩ := h₁
  obtain ⟨y,hy⟩ := h₂
  exact ⟨.ratio x y,Bool.and_eq_true_iff.mpr ⟨hx,hy⟩⟩

theorem Witness.mass (L : ℚ) (b : Row) (h₁ : Witness L {b with mass:=b.mass.left})
    (h₂ : Witness L {b with mass:=b.mass.right}) : Witness L b := by
  obtain ⟨x,hx⟩ := h₁
  obtain ⟨y,hy⟩ := h₂
  exact ⟨.mass x y,Bool.and_eq_true_iff.mpr ⟨hx,hy⟩⟩

theorem Witness.threshold (L : ℚ) (b : Row) (h₁ : Witness L (splitMass b 300).1)
    (h₂ : Witness L (splitMass b 300).2) : Witness L b := by
  obtain ⟨x,hx⟩ := h₁
  obtain ⟨y,hy⟩ := h₂
  exact ⟨.threshold x y,Bool.and_eq_true_iff.mpr ⟨hx,hy⟩⟩

theorem Witness.ratioRows (L : ℚ) (b : Row) {x y : Row} (hx : Witness L x) (hy : Witness L y)
    (xl : x = {b with ratio:=b.ratio.left}) (yl : y = {b with ratio:=b.ratio.right}) : Witness L b :=
  Witness.ratio L b (xl ▸ hx) (yl ▸ hy)

theorem Witness.massRows (L : ℚ) (b : Row) {x y : Row} (hx : Witness L x) (hy : Witness L y)
    (xl : x = {b with mass:=b.mass.left}) (yl : y = {b with mass:=b.mass.right}) : Witness L b :=
  Witness.mass L b (xl ▸ hx) (yl ▸ hy)

theorem Witness.thresholdRows (L : ℚ) (b : Row) {x y : Row} (hx : Witness L x) (hy : Witness L y)
    (xl : x = (splitMass b 300).1) (yl : y = (splitMass b 300).2) : Witness L b :=
  Witness.threshold L b (xl ▸ hx) (yl ▸ hy)

end Borcea.InnerRatioGrid
