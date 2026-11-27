import Borcea.EndpointPackedPlane
import Borcea.EndpointSectorHomogeneous

namespace Borcea.EndpointSectorPolynomial

def Expr.horner (v : Expr) (coefficients : List Expr) : Expr :=
  coefficients.foldr (fun c p => .add c (.mul v p)) (.C 0)

def Expr.fromRows (rows : List (List ℕ)) : Expr :=
  horner .X (rows.map (fun (row : List ℕ) => horner .Y (row.map (fun (n : ℕ) => .C (n:ℤ)))))

private theorem horner_nonneg (var : Expr) (l : List Expr) {x y : ℝ}
    (hv : 0 ≤ var.eval 1 x y) (hl : ∀ c ∈ l, 0 ≤ c.eval 1 x y) :
    0 ≤ (Expr.horner var l).eval 1 x y := by
  induction l with
  | nil => simp [Expr.horner,Expr.eval]
  | cons c l ih =>
    change 0 ≤ c.eval 1 x y + var.eval 1 x y * (Expr.horner var l).eval 1 x y
    exact add_nonneg (hl c (by simp)) (mul_nonneg hv (ih fun a ha => hl a (by simp [ha])))

private theorem rows_nonneg (rows : List (List ℕ)) {x y : ℝ} (hx : 0≤x) (hy : 0≤y) :
    0 ≤ (Expr.fromRows rows).eval 1 x y := by
  apply horner_nonneg .X _ (x:=x) (y:=y) hx
  intro _ h
  obtain ⟨row,_,rfl⟩ := List.mem_map.mp h
  apply horner_nonneg .Y _ (x:=x) (y:=y) hy
  intro _ h
  obtain ⟨n,_,rfl⟩ := List.mem_map.mp h
  change 0≤((n:ℤ):ℝ)
  simpa only [Int.cast_natCast] using (Nat.cast_nonneg (α:=ℝ) n)

/-- An exact base evaluation and a nonnegative coefficient table certify a
homogeneous ternary form on the closed positive octant. -/
theorem packed_nonneg (e : Expr) (rows : List (List ℕ)) (b d g : ℕ)
    (hb : 1<b) (hm : e.mass 1 1 1 + (Expr.fromRows rows).mass 1 1 1 < b)
    (hd : e.yDegree≤d ∧ (Expr.fromRows rows).yDegree≤d)
    (he : e.rval (1:ℤ) ((b^(d+1):ℕ):ℤ) (b:ℤ) =
      (Expr.fromRows rows).rval 1 ((b^(d+1):ℕ):ℤ) (b:ℤ))
    (hg : e.grade = .pure g)
    {t x y : ℝ} (ht : 0≤t) (hx : 0≤x) (hy : 0≤y) : 0≤e.eval t x y := by
  apply e.nonneg_of_plane hg _ ht hx hy
  intro u v hu hv
  rw [packed_plane e (Expr.fromRows rows) b d hb hm hd he]
  exact rows_nonneg rows hu hv

end Borcea.EndpointSectorPolynomial
