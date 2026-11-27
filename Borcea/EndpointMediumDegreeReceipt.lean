import Borcea.EndpointMediumRatio299Transfer

namespace Borcea.MediumShape
open BorceaVariance

/-- A receipt restricted to degree indices at least the given index. -/
inductive DegreeReceipt (d : ℕ) : Box → Prop
  | known {b : Box} (h : Receipt b) : DegreeReceipt d b
  | fork (b : Box) (k : Axis) (t : ℚ) (x : DegreeReceipt d (left b k t))
      (y : DegreeReceipt d (right b k t)) : DegreeReceipt d b
  | upper (b : Box) (t : ℚ) (ht : t ≤ d) (y : DegreeReceipt d (right b .degree t)) :
      DegreeReceipt d b

theorem DegreeReceipt.join {d : ℕ} (b : Box) (k : Axis) (t : ℚ) {x y : Box}
    (l : DegreeReceipt d x) (r : DegreeReceipt d y)
    (hx : x=left b k t) (hy : y=right b k t) : DegreeReceipt d b :=
  .fork b k t (hx ▸ l) (hy ▸ r)

theorem DegreeReceipt.trim {d : ℕ} (b : Box) (t : ℚ) {y : Box}
    (r : DegreeReceipt d y) (ht : t≤d) (hy : y=right b .degree t) : DegreeReceipt d b :=
  .upper b t ht (hy ▸ r)

theorem DegreeReceipt.at_degree {d : ℕ} {a s ρ m j : ℝ} (hm : (d:ℝ)≤m) {b : Box}
    (p : DegreeReceipt d b) (h : b.Contains a s ρ m j) :
    ∃ b' : Box, Receipt b' ∧ b'.Contains a s ρ m j := by
  induction p with
  | known r => exact ⟨_,r,h⟩
  | fork b k t _ _ l r => exact (contains_split h k t).elim l r
  | upper b t ht _ r =>
    apply r
    refine ⟨h.radius,h.second,h.ratio,⟨?_,h.degree.2⟩,h.angle⟩
    exact (show (t:ℝ) ≤ (d:ℝ) by exact_mod_cast ht).trans hm

theorem exclude_degree_receipt {m d : ℕ} (hm : 0<m) (hdm : d≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : Borcea.EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hA : a≤9/4) (ar dr mr : Borcea.FiniteCells.Interval)
    (ha : ar.Contains a) (hd : dr.Contains (m:ℝ))
    (lower : (mr.lo:ℝ)*a*secondMoment (reciprocalFamily a ζ)≤(mean (reciprocalFamily a ζ)).re)
    (upper : (mean (reciprocalFamily a ζ)).re≤(mr.hi:ℝ)*a*secondMoment (reciprocalFamily a ζ))
    (certificate : DegreeReceipt d ⟨ar,⟨0,1⟩,mr,dr,⟨0,1⟩⟩) : False := by
  obtain ⟨ρ,j,ray,hs,hs1,hj,hj1,cap,hρ,mean⟩ := physical_ray hm v ζ hζ hA
  have coeff := mul_pos v.radius_pos hs
  have hρb : mr.Contains ρ := by
    rw [hρ] at lower upper
    exact ⟨(mul_le_mul_iff_left₀ coeff).mp (by linarith only [lower]),
      (mul_le_mul_iff_left₀ coeff).mp (by linarith only [upper])⟩
  obtain ⟨b',proof,hb'⟩ := certificate.at_degree (by exact_mod_cast hdm : (d:ℝ)≤(m:ℝ))
    (a:=a) (s:=_) (ρ:=ρ) (j:=j)
    ⟨ha,by simpa [FiniteCells.Interval.Contains] using And.intro hs.le hs1,hρb,hd,
      by simpa [FiniteCells.Interval.Contains] using And.intro hj hj1⟩
  exact receipt_sound hm v ζ hζ rfl hρ cap hj mean ray proof hb'

end Borcea.MediumShape