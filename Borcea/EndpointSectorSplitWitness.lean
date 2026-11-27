import Borcea.EndpointSectorCover

namespace Borcea.EndpointSectorPolynomial

private theorem half_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ r/2 := by linarith
@[simp] private theorem twice_half (r : ℝ) : 2*(r/2)=r := by ring

theorem Expr.nonneg_children (e : Expr) (axis : SplitAxis)
    (hl : ∀ {t x y : ℝ}, 0≤t → 0≤x → 0≤y → 0≤(e.splitLeft axis).eval t x y)
    (hr : ∀ {t x y : ℝ}, 0≤t → 0≤x → 0≤y → 0≤(e.splitRight axis).eval t x y)
    {t x y : ℝ} (ht : 0≤t) (hx : 0≤x) (hy : 0≤y) : 0≤e.eval t x y := by
  cases axis with
  | tx =>
    rcases le_total t x with h | h
    · have hp := hl ht (half_nonneg (sub_nonneg.mpr h)) (half_nonneg hy)
      simpa [Expr.splitLeft,Expr.eval,show t+2*((x-t)/2)=x by ring] using hp
    · have hp := hr (half_nonneg (sub_nonneg.mpr h)) hx (half_nonneg hy)
      simpa [Expr.splitRight,Expr.eval,show x+2*((t-x)/2)=t by ring] using hp
  | ty =>
    rcases le_total t y with h | h
    · have hp := hl ht (half_nonneg hx) (half_nonneg (sub_nonneg.mpr h))
      simpa [Expr.splitLeft,Expr.eval,show t+2*((y-t)/2)=y by ring] using hp
    · have hp := hr (half_nonneg (sub_nonneg.mpr h)) (half_nonneg hx) hy
      simpa [Expr.splitRight,Expr.eval,show y+2*((t-y)/2)=t by ring] using hp
  | xy =>
    rcases le_total x y with h | h
    · have hp := hl (half_nonneg ht) hx (half_nonneg (sub_nonneg.mpr h))
      simpa [Expr.splitLeft,Expr.eval,show x+2*((y-x)/2)=y by ring] using hp
    · have hp := hr (half_nonneg ht) (half_nonneg (sub_nonneg.mpr h)) hy
      simpa [Expr.splitRight,Expr.eval,show y+2*((x-y)/2)=x by ring] using hp

end Borcea.EndpointSectorPolynomial
