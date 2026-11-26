import Borcea.FiniteCells148Direct
import Borcea.FiniteCellsBetaTable
import Borcea.DirectBeta
import Borcea.SmallMark

namespace Borcea.FiniteCells

open FiniteExclusions FiniteBeta BorceaVariance MeasureTheory

private theorem beta_template_excludes (z : Fin 148 → ℂ) (i : Fin 148) (a : ℝ)
    (ha : 0 ≤ a) (hi : z i = (a:ℂ)) (hc : ∑ j, z j = 0) (hp : variance (33/20) z < 1)
    (hf : ∀ w, (rootPoly z).derivative.eval w = 0 → 1 ≤ dist (z i) w)
    (ζ : Fin 147 → ℂ) (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots)
    (cell : Cell) (hc' : cell.Contains a ‖mean (reciprocalFamily a ζ)‖
      (secondMoment (reciprocalFamily a ζ)) ‖(rootPoly z).eval 0‖)
    (t : BetaTemplate) (ht : t.Valid) (cov : t.Covers cell) : False := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let M := ‖(rootPoly z).eval 0‖
  let V : ℚ := 146/147*localCap cell.m.lo
  obtain ⟨hd,hR0,hS1,hK0,hC0,hSC,hK,hI,hsmall⟩ := ht
  obtain ⟨hal,hrl,hsl,hX,hS,hR,hH,hA⟩ := cov
  obtain ⟨d,hcost⟩ := cost_center148 hp
  have hU := local148 hc hp d hcost.le _ hc'.2.2.2.1
  have hb := physical_beta_box (n := 148) (by decide) z i a ha hi hc hf ζ hζ _ V hU
    (by norm_num [V]) cell.box ⟨hal,hrl,hsl⟩ (Cell.box_contains hc')
  have hH' : (t.H:ℝ) ≤ 2*a*(mean q).re-a^2*s :=
    (show (t.H:ℝ) ≤ cell.box.betaH V by exact_mod_cast hH).trans hb.1
  have hA' : (t.A:ℝ) ≤ a^2*s :=
    (show (t.A:ℝ) ≤ cell.box.betaAA by exact_mod_cast hA).trans hb.2
  have hbeta (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
      beta a (mean q) s x ≤ 1+(((-t.H-t.A):ℚ):ℝ)*x+(t.A:ℝ)*x^2 := by
    push_cast
    unfold beta
    nlinarith only [mul_le_mul_of_nonneg_right hH' hx.1,
      mul_le_mul_of_nonneg_right hA' (mul_nonneg hx.1 (sub_nonneg.mpr hx.2))]
  have hr : ∀ j, 1 ≤ ‖(a:ℂ)-ζ j‖ := by
    intro j
    have hmem : ζ j ∈ (rootPoly z).derivative.roots := by
      rw [← hζ,Multiset.mem_coe,List.mem_ofFn]
      exact ⟨j,rfl⟩
    simpa [hi,dist_eq_norm] using hf _ (Polynomial.isRoot_of_mem_roots hmem)
  have hq (j : Fin 147) : ‖q j‖ ≤ 1 := by
    rw [show q j = ((a:ℂ)-ζ j)⁻¹ from rfl,norm_inv]
    exact inv_le_one_of_one_le₀ (hr j)
  have hs0 : 0 ≤ s := QuadraticTangZhang.secondMoment_nonneg _
  have hs : s ≤ (t.S:ℝ) := hc'.2.2.1.2.trans (by exact_mod_cast hS)
  have hk0 : 0 ≤ (t.K:ℝ) := by exact_mod_cast hK0
  have hk : factorMean q a 1 ≤ (t.K:ℝ) := by
    rcases hK with hk | hk
    · apply (factor_mean_le_reciprocal_power (n := 148) (by decide) z d hc hcost.le a ζ hζ hr).trans
      apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg hs0 _) hk0 (by decide : (19:ℕ) ≠ 0)).mp
      rw [← Real.rpow_mul_natCast hs0,show (6/19:ℝ)*(19:ℕ)=6 by norm_num]
      exact (by exact_mod_cast (pow_le_pow_left₀ hs0 hs 6).trans (show (t.S:ℝ)^6 ≤ (t.K:ℝ)^19 by exact_mod_cast hk))
    · have sq := (factorMean_sq_le_beta (by decide : 0<147) q a 1).trans (hbeta 1 (by simp))
      apply (pow_le_pow_iff_left₀ (factorMean_nonneg _ _ _) hk0 (by decide : (2:ℕ) ≠ 0)).mp
      apply sq.trans
      push_cast
      have hrc : 1-(t.H:ℝ) ≤ (t.K:ℝ)^2 := by exact_mod_cast hk
      linarith
  have hz : (rootPoly z).derivative.eval (z i) ≠ 0 := by
    intro he
    have hw := hf (z i) he
    norm_num at hw
  have hM : ∏ j, ‖z j‖ ≤ M := by simp [M,rootPoly,Polynomial.eval_prod]
  have phys := direct_physical_integral_bound (m := 147) (by decide) z i hi hz ζ hζ hk hM
  change 1 ≤ (t.K:ℝ)^147 + _*(M*‖mean q‖*(Real.sqrt s)^147) +
    a^2*(∫ x in (0:ℝ)..1, x*directMajorant q a x) at phys
  norm_num only [Nat.cast_ofNat] at phys
  have hI' : 0 ≤ (t.I:ℝ) := by exact_mod_cast hI
  have hcap := direct_exact_quadratic_remainder (by decide : 0<147) q hq a 73 (by decide)
    t.A (-t.H-t.A) hd hbeta
  change (∫ x in (0:ℝ)..1, x*directMajorant q a x) ≤ 147*Real.sqrt s*(t.I:ℝ) at hcap
  have hC : Real.sqrt s ≤ (t.C:ℝ) :=
    (Real.sqrt_le_left (by exact_mod_cast hC0)).mpr (hs.trans (by exact_mod_cast hSC))
  have hci := hcap.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hC (by norm_num : (0:ℝ) ≤ 147)) hI')
  have hab := pow_le_pow_left₀ ha (hc'.1.2.trans (show (cell.a.hi:ℝ) ≤ t.X by exact_mod_cast hX)) 2
  have hCi0 : 0 ≤ 147*(t.C:ℝ)*(t.I:ℝ) := by
    have : 0 ≤ (t.C:ℝ) := by exact_mod_cast hC0
    positivity
  have hinter := (mul_le_mul_of_nonneg_left hci (sq_nonneg a)).trans
    (mul_le_mul_of_nonneg_right hab hCi0)
  have hM0 : 0 ≤ M := norm_nonneg _
  have hRR : M*‖mean q‖ ≤ (t.R:ℝ) := by
    rw [mul_comm]
    exact (mul_le_mul hc'.2.1.2 hc'.2.2.2.2 hM0
      ((norm_nonneg _).trans hc'.2.1.2)).trans (by exact_mod_cast hR)
  have hs1 : s ≤ 1 := hs.trans (by exact_mod_cast hS1)
  have hp73 : (Real.sqrt s)^147 ≤ (t.S:ℝ)^73 := by
    calc
      _ ≤ (Real.sqrt s)^146 := pow_le_pow_of_le_one (Real.sqrt_nonneg _)
        ((Real.sqrt_le_left (by norm_num)).mpr (by linarith)) (by decide)
      _ = s^73 := by rw [show 146=2*73 by decide,pow_mul,Real.sq_sqrt hs0]
      _ ≤ _ := pow_le_pow_left₀ hs0 hs _
  have hpEnd := mul_le_mul hRR hp73 (pow_nonneg (Real.sqrt_nonneg _) 147)
    (show 0 ≤ (t.R:ℝ) by exact_mod_cast hR0)
  have impossible : (t.K:ℝ)^147+(147/148)*(t.R:ℝ)*(t.S:ℝ)^73+
      (t.X:ℝ)^2*(147*(t.C:ℝ)*(t.I:ℝ)) < 1 := by
    have hh : ((t.K^147+(147/148)*t.R*t.S^73+t.X^2*(147*t.C*t.I):ℚ):ℝ) <
        ((1:ℚ):ℝ) := Rat.cast_lt.mpr hsmall
    push_cast at hh
    exact hh
  linarith only [phys,hinter,hpEnd,impossible]

def remaining148BetaOn (tree : Tree) : List Cell := (remaining148DirectOn tree).filter
  (fun c => !betaReject c && decide (1/10 < c.a.hi))

abbrev remaining148Beta := remaining148BetaOn degree148Tree

/-- Every admissible degree-148 tuple belongs to the residual after the
direct primitive and exact integral templates, including their boundaries. -/
theorem degree148_beta_remainder (z : Fin 148 → ℂ) (i : Fin 148) (a : ℝ)
    (ha : 0 ≤ a) (hi : z i = (a:ℂ)) (hc : ∑ j, z j = 0) (hp : variance (33/20) z < 1)
    (hf : ∀ w, (rootPoly z).derivative.eval w = 0 → 1 ≤ dist (z i) w)
    (tree : Tree := degree148Tree) :
    ∃ ζ : Fin 147 → ℂ, ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots ∧
      ∃ c ∈ remaining148BetaOn tree, c.Contains a ‖mean (reciprocalFamily a ζ)‖
        (secondMoment (reciprocalFamily a ζ)) ‖(rootPoly z).eval 0‖ := by
  obtain ⟨ζ,hζ,c,hmem,hc'⟩ := degree148_direct_remainder z i a ha hi hc hp hf tree
  obtain ⟨d,hcost⟩ := cost_center148 hp
  have hpos := (small_mark_148 z i a ha hi d hc hcost.le hf).trans_le hc'.1.2
  have hpos' : (1/10:ℚ) < c.a.hi := Rat.cast_lt.mp
    (show ((1/10:ℚ):ℝ) < (c.a.hi:ℝ) by push_cast; exact hpos)
  have hn : betaReject c = false := by
    cases hh : betaReject c with
    | false => rfl
    | true =>
      obtain ⟨t,ht,hcov⟩ := List.any_eq_true.mp hh
      exact (beta_template_excludes z i a ha hi hc hp hf ζ hζ c hc' t (beta_valid t ht)
        (of_decide_eq_true hcov)).elim
  refine ⟨ζ,hζ,c,List.mem_filter.mpr ⟨hmem,?_⟩,hc'⟩
  simp only [hn,Bool.not_false,Bool.true_and,decide_eq_true_eq]
  exact hpos'

end Borcea.FiniteCells
