import Borcea.FiniteCells
import Borcea.FiniteCells148Data
import Borcea.FiniteExclusions
import Borcea.FiniteProduct
import Borcea.FiniteCellsSlab

/-! Kernel-checked partial replay of the degree-148 inner subdivision. -/
namespace Borcea.FiniteCells

open FiniteExclusions BorceaVariance

def Cell.box (c : Cell) : Box := ⟨c.a.lo,c.a.hi,c.r.lo,c.r.hi,c.s.lo,c.s.hi⟩

theorem Cell.box_contains {c : Cell} {a r s m : ℝ} (h : c.Contains a r s m) :
    c.box.Contains a r s := ⟨h.1.1,h.1.2,h.2.1.1,h.2.1.2,h.2.2.1.1,h.2.2.1.2⟩

def ordinaryCap : ℚ := 289/100
def localCap (L : ℚ) : ℚ :=
  if 1/2 ≤ L then 1+1*(3/200) else if 1/4 ≤ L then 1+2*(3/200)
  else if 1/8 ≤ L then 1+3*(3/200) else if 1/16 ≤ L then 1+4*(3/200)
  else if 1/32 ≤ L then 1+5*(3/200) else ordinaryCap

def acceptProduct (U : ℚ) (b : Box) : Bool := decide
  (107/100 < (148/147:ℚ)*(U+b.ah^2)*b.sh)

def reject148 (c : Cell) : Bool :=
  let U := localCap c.m.lo
  c.box.rejects (146/147*U) || !acceptProduct U c.box

theorem reject148_sound {a r s m : ℝ} (c : Cell) (hc : c.Contains a r s m)
    (h : Feasible a r s (((146/147:ℚ)*localCap c.m.lo : ℚ):ℝ))
    (hU0 : 0 ≤ ((localCap c.m.lo : ℚ):ℝ))
    (hprod : (148:ℝ)^2 ≤ (148/147*(↑(localCap c.m.lo)+a^2)*s)^147) :
    reject148 c = false := by
  let U := localCap c.m.lo
  have hb := Cell.box_contains hc
  have hs0 := (sq_nonneg r).trans h.mean_square
  have ha2 := pow_le_pow_left₀ h.radius_nonneg hb.2.1 2
  change 0 ≤ (U:ℝ) at hU0
  have hlo : 0 ≤ (148/147:ℝ)*((U:ℝ)+a^2)*s := by positivity
  have hhi : (148/147:ℝ)*(↑U+a^2)*s ≤
      (148/147:ℝ)*(↑U+(c.box.ah:ℝ)^2)*(c.box.sh:ℝ) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add_right ha2 _) (by norm_num))
      hb.2.2.2.2.2 hs0 (by positivity)
  have hl : (107/100:ℝ) < (148/147:ℝ)*(↑U+(c.box.ah:ℝ)^2)*(c.box.sh:ℝ) := by
    by_contra! hle
    have hbad := hprod.trans (pow_le_pow_left₀ hlo (hhi.trans hle) 147)
    norm_num at hbad
  have hcheck : acceptProduct U c.box = true := by
    apply decide_eq_true
    have hcast : ((107/100:ℚ):ℝ) < (((148/147:ℚ)*(U+c.box.ah^2)*c.box.sh:ℚ):ℝ) := by
      push_cast
      exact hl
    exact Rat.cast_lt.mp hcast
  simp only [reject148,box_sound h hb,Bool.false_or]
  change (!acceptProduct U c.box) = false
  simp [hcheck]

def inner148 : Cell := ⟨⟨0,5⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩

/-- Explicit dyadic boxes still requiring other source inequalities. -/
def remaining148On (tree : Tree) : List Cell := tree.remaining reject148 inner148

abbrev remaining148 := remaining148On degree148Tree

private theorem ordinary148 {z : Fin 148 → ℂ} (hc : ∑ j, z j = 0)
    (hp : variance (33/20) z < 1) :
    (∑ j, ‖z j‖^2) / 148 ≤ (ordinaryCap:ℝ) := by
  have h := variance_power_cap (n := 148) (by decide) z hc hp
  norm_num only [Nat.cast_ofNat] at h
  by_contra! hlt
  have hh := pow_lt_pow_left₀ hlt (by norm_num [ordinaryCap]) (by decide : (33:ℕ) ≠ 0)
  have := lt_of_lt_of_le hh h
  norm_num [ordinaryCap] at this

theorem local148 {z : Fin 148 → ℂ} (hc : ∑ j, z j = 0) (hp : variance (33/20) z < 1)
    (d : ℂ) (hd : ∑ j, ‖z j-d‖^(33/20:ℝ) ≤ 148)
    (L : ℚ) (hL : (L:ℝ) ≤ ‖(rootPoly z).eval 0‖) :
    (∑ j, ‖z j‖^2)/148 ≤ (localCap L:ℝ) := by
  have slab (k : ℕ) (hk : k ≤ 5) (h : (2:ℚ)⁻¹^k ≤ L) :
      (∑ j, ‖z j‖^2)/148 ≤ 1+(k:ℝ)*(3/200) := by
    have hh : ((((2:ℚ)⁻¹^k) : ℚ):ℝ) ≤ L := Rat.cast_le.mpr h
    push_cast at hh
    exact slab148 d hc hd k hk (hh.trans hL)
  unfold localCap
  split_ifs with h1 h2 h3 h4 h5
  · simpa using slab 1 (by decide) (by norm_num; exact h1)
  · simpa using slab 2 (by decide) (by norm_num; exact h2)
  · simpa using slab 3 (by decide) (by norm_num; exact h3)
  · simpa using slab 4 (by decide) (by norm_num; exact h4)
  · simpa using slab 5 (by decide) (by norm_num; exact h5)
  · exact ordinary148 hc hp

private theorem feasible_mono {a r s V W : ℝ} (h : Feasible a r s V) (hw : V ≤ W) :
    Feasible a r s W := by
  have hs := (sq_nonneg r).trans h.mean_square
  exact { h with
    inverse := h.inverse.trans (mul_le_mul_of_nonneg_left (add_le_add_right hw _) hs)
    displacement := h.displacement.trans (mul_le_mul_of_nonneg_right (by linarith)
      (sub_nonneg.mpr h.second_le_one))
    covariance := h.covariance.trans (mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr h.mean_square)) }

theorem cost_center148 {z : Fin 148 → ℂ} (hp : variance (33/20) z < 1) :
    ∃ d : ℂ, ∑ j, ‖z j-d‖^(33/20:ℝ) < 148 := by
  obtain ⟨d,hd⟩ := exists_lt_of_ciInf_lt hp
  have hc' := (Real.rpow_inv_lt_iff_of_pos (by positivity) zero_le_one
    (by norm_num : 0 < (33/20:ℝ))).1 hd
  simp only [dist_eq_norm,Real.one_rpow,Nat.cast_ofNat] at hc'
  exact ⟨d,by linarith⟩

/-- Any normalized degree-148 counterexample with a marked radius at most
five must lie in the explicitly retained list. The four coordinates include
the absolute value of the constant term of the monic polynomial. -/
theorem degree148_remainder (z : Fin 148 → ℂ) (i : Fin 148) (a : ℝ)
    (ha : 0 ≤ a) (ha5 : a ≤ 5) (hi : z i = (a:ℂ)) (hc : ∑ j, z j = 0)
    (hp : variance (33/20) z < 1)
    (hf : ∀ w, (rootPoly z).derivative.eval w = 0 → 1 ≤ dist (z i) w)
    (tree : Tree := degree148Tree) :
    ∃ ζ : Fin (148-1) → ℂ, ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots ∧
      ‖mean (reciprocalFamily a ζ)‖ ≤ 1 ∧
      ∃ c ∈ remaining148On tree, c.Contains a ‖mean (reciprocalFamily a ζ)‖
        (secondMoment (reciprocalFamily a ζ)) ‖(rootPoly z).eval 0‖ := by
  obtain ⟨d,hcost⟩ := cost_center148 hp
  have hm1 := strict_centroid_product_33_20 z d hc hcost
  let u := (∑ j, ‖z j‖^2)/148
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  obtain ⟨ζ,hζ,h⟩ := physical_feasibility_of_cap (n := 148) (by decide) z i a ha hi hc
    u (146/147*u) le_rfl (by norm_num) hf
  have hd : (rootPoly z).derivative.eval (z i) ≠ 0 := by
    intro hz
    have hf0 := hf (z i) hz
    norm_num at hf0
  have hr1 : ‖mean (reciprocalFamily a ζ)‖ ≤ 1 := by nlinarith [h.mean_square,h.second_le_one]
  refine ⟨ζ,hζ,hr1,Tree.cover_remaining (t := tree) (c := inner148) ?_ ?_⟩
  · intro c hcontains
    have hlocal := local148 hc hp d hcost.le _ hcontains.2.2.2.1
    have hprod := product_test_enum (n := 148) (by decide) z i a hi hc hd _ hlocal ζ hζ
    apply reject148_sound c hcontains _ (hu0.trans hlocal) (by simpa using hprod)
    apply feasible_mono h
    push_cast
    exact mul_le_mul_of_nonneg_left hlocal (by norm_num)
  ·
    have hs0 := (sq_nonneg _).trans h.mean_square
    simpa [inner148,Cell.Contains,Interval.Contains] using
    (show (0 ≤ a ∧ a ≤ 5) ∧
      (0 ≤ ‖mean (reciprocalFamily a ζ)‖ ∧ ‖mean (reciprocalFamily a ζ)‖ ≤ 1) ∧
      (0 ≤ secondMoment (reciprocalFamily a ζ) ∧ secondMoment (reciprocalFamily a ζ) ≤ 1) ∧
      (0 ≤ ‖(rootPoly z).eval 0‖ ∧ ‖(rootPoly z).eval 0‖ ≤ 1) from
      ⟨⟨ha,ha5⟩,⟨h.mean_nonneg,hr1⟩,⟨hs0,h.second_le_one⟩,norm_nonneg _,hm1.le⟩)

end Borcea.FiniteCells
