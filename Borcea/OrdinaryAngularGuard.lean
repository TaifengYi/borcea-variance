import Borcea.OrdinaryAngularEndpoint

namespace Borcea.FiniteExclusions.OrdinaryAngular

open FiniteCells OrdinaryRays Support

noncomputable def massExp (p : TraceProfile) : ℝ := (p.num:ℝ)/p.den

noncomputable def BudgetAt (p : TraceProfile) (a y v : ℝ) : Prop :=
  a^(massExp p)+(radialSq a y v)^(massExp p/2)+
    (p.others:ℝ)*(radialSq (2*a) y v/(p.others:ℝ)^2)^(massExp p/2) ≤ p.budget

structure SquareWitness where
  a : ℚ
  y : ℚ
  power : ℚ

structure Guard where
  node : ℚ
  aPower : ℚ
  first : SquareWitness
  second : SquareWitness

private def affineFloor (v : ℚ) (I : Interval) := min (v*I.lo) (v*I.hi)

private theorem affine_lower (v : ℚ) (I : Interval) {a : ℝ} (ha : I.Contains a) :
    (affineFloor v I:ℝ)≤(v:ℝ)*a := by
  change ((min _ _:ℚ):ℝ)≤_
  simp only [Rat.cast_min,Rat.cast_mul]
  rcases le_total 0 (v:ℝ) with h | h
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left ha.1 h)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left ha.2 h)

def floorSq (c w : ℚ) (A I : Interval) (t : SquareWitness) : ℚ :=
  max 0 (affineFloor (2*(t.a-t.y*w)*c) A + affineFloor (2*(t.y-t.a*w)) I -
    (t.a^2+t.y^2-2*t.a*t.y*w))

private theorem floorSq_bound {a y v : ℝ} (c w : ℚ) (A I : Interval) (t : SquareWitness)
    (ha : A.Contains a) (hy : I.Contains y) (hc : 0≤(c:ℝ)) (ha0 : 0≤a) (hy0 : 0≤y)
    (hw : (w:ℝ)^2≤1) (hvw : v≤(w:ℝ)) :
    (floorSq c w A I t:ℝ)≤radialSq ((c:ℝ)*a) y v := by
  have hwu : (w:ℝ)≤1 := by nlinarith only [hw,sq_nonneg ((w:ℝ)-1)]
  simp only [floorSq,Rat.cast_max,Rat.cast_zero,max_le_iff]
  refine ⟨radialSq_nonneg (mul_nonneg hc ha0) hy0 (hvw.trans hwu),?_⟩
  have aL := affine_lower (2*(t.a-t.y*w)*c) A ha
  have yL := affine_lower (2*(t.y-t.a*w)) I hy
  push_cast at aL yL ⊢
  dsimp [radialSq]
  nlinarith only [aL,yL,
    sq_nonneg (((c:ℝ)*a-t.a)-(w:ℝ)*(y-t.y)),
    mul_nonneg (sub_nonneg.mpr hw) (sq_nonneg (y-t.y)),
    mul_nonneg (mul_nonneg (mul_nonneg hc ha0) hy0) (sub_nonneg.mpr hvw)]

def guardOK (p : TraceProfile) (I : Interval) (g : Guard) : Bool :=
  decide (0<p.den ∧ 0<p.others ∧ 0≤p.mark.lo ∧ 0≤I.lo ∧ g.node^2≤1 ∧
    0≤g.aPower ∧ g.aPower^p.den≤p.mark.lo^p.num ∧
    0≤g.first.power ∧ g.first.power^(2*p.den)≤(floorSq 1 g.node p.mark I g.first)^p.num ∧
    0≤g.second.power ∧ g.second.power^(2*p.den)≤
      ((floorSq 2 g.node p.mark I g.second)/(p.others:ℚ)^2)^p.num ∧
    p.budget < g.aPower+g.first.power+(p.others:ℚ)*g.second.power)

private theorem rational_lower {p d : ℕ} (hd : 0<d) {b x y : ℝ}
    (hb : 0≤b) (hx : 0≤x) (hxy : x≤y) (h : b^d ≤ x^p) :
    b≤y^((p:ℝ)/(d:ℝ)) := by
  have hy := hx.trans hxy
  apply (pow_le_pow_iff_left₀ hb (Real.rpow_nonneg hy _) hd.ne').mp
  rw [← Real.rpow_mul_natCast hy,div_mul_cancel₀ _ (show (d:ℝ)≠0 by exact_mod_cast hd.ne'),
    Real.rpow_natCast]
  exact h.trans (pow_le_pow_left₀ hx hxy p)

/-- The fixed root and the centroid force the cosine above a certified
lower endpoint on this entire radial interval. -/
theorem guard_sound (p : TraceProfile) (I : Interval) (g : Guard) (hg : guardOK p I g)
    {a y v : ℝ} (ha : p.mark.Contains a) (hy : I.Contains y) (budget : BudgetAt p a y v) :
    (g.node:ℝ)<v := by
  obtain ⟨hd,hm,ha0,hy0,hw,hA,haP,h1,h1P,h2,h2P,hex⟩ := of_decide_eq_true hg
  by_contra! hv
  have ha' := (show (0:ℝ)≤p.mark.lo by exact_mod_cast ha0).trans ha.1
  have hy' := (show (0:ℝ)≤I.lo by exact_mod_cast hy0).trans hy.1
  have hw' : (g.node:ℝ)^2≤1 := by exact_mod_cast hw
  have const1 := floorSq_bound 1 g.node p.mark I g.first ha hy (by norm_num) ha' hy' hw' hv
  have const2 := floorSq_bound 2 g.node p.mark I g.second ha hy (by norm_num) ha' hy' hw' hv
  norm_num only [Rat.cast_one,Rat.cast_ofNat,one_mul] at const1 const2
  have hA' := rational_lower hd (show (0:ℝ)≤g.aPower by exact_mod_cast hA)
    (show (0:ℝ)≤p.mark.lo by exact_mod_cast ha0) ha.1
    (show (g.aPower:ℝ)^p.den ≤ (p.mark.lo:ℝ)^p.num by exact_mod_cast haP)
  have h1f : (0:ℝ)≤(floorSq 1 g.node p.mark I g.first:ℝ) := by
    exact_mod_cast (le_max_left 0 _ : 0≤floorSq 1 g.node p.mark I g.first)
  have h2f : (0:ℝ)≤(floorSq 2 g.node p.mark I g.second:ℝ) := by
    exact_mod_cast (le_max_left 0 _ : 0≤floorSq 2 g.node p.mark I g.second)
  have pos : 0<2*p.den := by omega
  have expEq : (p.num:ℝ)/(↑(2*p.den):ℝ) = massExp p/2 := by
    dsimp [massExp]; push_cast; ring
  have b1 := rational_lower pos (show (0:ℝ)≤g.first.power by exact_mod_cast h1) h1f const1
    (show (g.first.power:ℝ)^(2*p.den)≤(floorSq 1 g.node p.mark I g.first:ℝ)^p.num by exact_mod_cast h1P)
  have b2 := rational_lower pos (show (0:ℝ)≤g.second.power by exact_mod_cast h2)
    (div_nonneg h2f (sq_nonneg (p.others:ℝ))) (div_le_div_of_nonneg_right const2 (sq_nonneg (p.others:ℝ)))
    (show (g.second.power:ℝ)^(2*p.den)≤
      ((floorSq 2 g.node p.mark I g.second:ℝ)/(p.others:ℝ)^2)^p.num by exact_mod_cast h2P)
  rw [expEq] at b1 b2
  change (g.aPower:ℝ) ≤ a^(massExp p) at hA'
  have final := add_le_add (add_le_add hA' b1) (mul_le_mul_of_nonneg_left b2 (Nat.cast_nonneg p.others))
  exact (show (p.budget:ℝ)<(g.aPower:ℝ)+g.first.power+(p.others:ℝ)*g.second.power by
    exact_mod_cast hex).not_ge (final.trans budget)

end Borcea.FiniteExclusions.OrdinaryAngular
