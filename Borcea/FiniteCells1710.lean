import Borcea.FiniteCells148Beta
import Borcea.FiniteCells1710Data
import Borcea.RootLogRegister

namespace Borcea.FiniteCells

open BorceaVariance

/-- At the normalization used by the finite registers, a violation at a
larger exponent also satisfies the strict budget at every smaller exponent. -/
theorem variance_lt_one_at_smaller {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : variance q z < 1) :
    variance p z < 1 := by
  obtain ⟨d, hd⟩ := exists_lt_of_ciInf_lt hq
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hqR := hp.trans_le hpq
  have hmean : (∑ j, dist (z j) d^q)/(n:ℝ) < 1 := by
    simpa using (Real.rpow_inv_lt_iff_of_pos (by positivity) zero_le_one hqR).1 hd
  have jt := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
    (fun _ : Fin n => (n:ℝ)⁻¹) (fun j => dist (z j) d^p)
    (by intros; positivity) (by simp [nsmul_eq_mul,hnR.ne'])
    (fun _ _ => Real.rpow_nonneg dist_nonneg _) ((one_le_div hp).2 hpq)
  have heq (x : ℝ) (hx : 0 ≤ x) : (x^p)^(q/p)=x^q := by
    rw [← Real.rpow_mul hx]
    congr 1
    field_simp
  simp only [← Finset.mul_sum,heq _ dist_nonneg,← div_eq_inv_mul] at jt
  have hlt : (∑ j, dist (z j) d^p)/(n:ℝ) < 1 := by
    by_contra! h
    exact (Real.one_le_rpow h (div_nonneg hqR.le hp.le)).not_gt (jt.trans_lt hmean)
  apply (ciInf_le (f := fun c : ℂ => ((∑ j, dist (z j) c^p)/(n:ℝ))^p⁻¹)
    ⟨0,by rintro _ ⟨c,rfl⟩; positivity⟩ d).trans_lt
  exact Real.rpow_lt_one (by positivity) hlt (inv_pos.mpr hp)

open FiniteExclusions

def logRow (A : ℚ) : Fin 128 :=
  ⟨min ((256*A).ceil.toNat-1) 127,lt_of_le_of_lt (min_le_right _ _) (by decide)⟩

def logReject (c : Cell) : Bool :=
  let u := logRow c.a.hi
  decide (c.a.hi ≤ RootLog.upper u ∧ 147*((RootLog.row u).cap+(c.s.hi-1)/2)+3/4 ≤ 499/100)

def remainingLogOn (tree : Tree) : List Cell := (remaining148BetaOn tree).filter (fun c => !logReject c)

abbrev remaining1710 := remainingLogOn degree148Tree1710

theorem degree148_log_remainder (tree : Tree) (z : Fin 148 → ℂ) (i : Fin 148) (a : ℝ)
    (ha : 0 ≤ a) (hi : z i = (a:ℂ)) (hc : ∑ j, z j = 0) (hv : variance (33/20) z < 1)
    (hf : ∀ w, (rootPoly z).derivative.eval w = 0 → 1 ≤ dist (z i) w) :
    ∃ ζ : Fin 147 → ℂ, ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots ∧
      ∃ c ∈ remainingLogOn tree, c.Contains a ‖mean (reciprocalFamily a ζ)‖
        (secondMoment (reciprocalFamily a ζ)) ‖(rootPoly z).eval 0‖ := by
  obtain ⟨ζ,hζ,c,hmem,hc'⟩ := degree148_beta_remainder z i a ha hi hc hv hf tree
  obtain ⟨d,hcost⟩ := cost_center148 hv
  have hkeep : logReject c = false := by
    unfold logReject
    apply decide_eq_false
    rintro ⟨hu,hfail⟩
    exact (RootLog.physical148 i a ha hi d hc hcost.le hf ζ hζ c.a.hi c.s.hi
      hc'.1.2 hc'.2.2.1.2 _ hu).not_ge hfail
  exact ⟨ζ,hζ,c,List.mem_filter.mpr ⟨hmem,by simp [hkeep]⟩,hc'⟩

/-- The same verified inequalities apply directly to the distinct 17/10
source register and to every higher exponent. -/
theorem degree148_1710_remainder {p : ℝ} (hp : 17/10 ≤ p) (z : Fin 148 → ℂ)
    (i : Fin 148) (a : ℝ) (ha : 0 ≤ a) (hi : z i = (a:ℂ)) (hc : ∑ j, z j = 0)
    (hv : variance p z < 1)
    (hf : ∀ w, (rootPoly z).derivative.eval w = 0 → 1 ≤ dist (z i) w) :
    ∃ ζ : Fin 147 → ℂ, ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots ∧
      ∃ c ∈ remaining1710, c.Contains a ‖mean (reciprocalFamily a ζ)‖
        (secondMoment (reciprocalFamily a ζ)) ‖(rootPoly z).eval 0‖ :=
  degree148_log_remainder degree148Tree1710 z i a ha hi hc
    (variance_lt_one_at_smaller (by decide) z (by norm_num) (by linarith) hv) hf

end Borcea.FiniteCells
