import Borcea.AngularProbe

/-! Cubic and quartic signed-moment error radii in the angular probe. -/

namespace Borcea

open scoped ComplexConjugate

private lemma centered_energy {m : ℕ} (q : Fin m → ℂ) (μ : ℂ)
    (hμ : ∑ i, q i = (m:ℂ)*μ) :
    ∑ i, ‖q i-μ‖^2 = (∑ i, ‖q i‖^2) - (m:ℝ)*‖μ‖^2 := by
  simp only [Complex.sq_norm,Complex.normSq_sub,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,
    ← Complex.re_sum, ← Finset.sum_mul,hμ,mul_assoc,Complex.mul_conj]
  simp [Complex.mul_re]
  ring

private lemma centered_product {m : ℕ} (q p : Fin m → ℂ) (μ β : ℂ)
    (hμ : ∑ i, q i = (m:ℂ)*μ) (hβ : ∑ i, p i = (m:ℂ)*β) :
    ∑ i, (q i-μ)*(p i-β) = (∑ i, q i*p i) - (m:ℂ)*μ*β := by
  simp only [sub_mul,mul_sub,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,hμ,hβ,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

private lemma square_centered_energy {m : ℕ} (q : Fin m → ℂ) (β : ℂ) {s : ℝ}
    (hβ : ∑ i, (q i)^2 = (m:ℂ)*β) (hs : ∑ i, ‖q i‖^2 = (m:ℝ)*s)
    (hunit : ∀ i, ‖q i‖ ≤ 1) :
    ∑ i, ‖(q i)^2-β‖^2 ≤ (m:ℝ)*(s-‖β‖^2) := by
  rw [centered_energy _ _ hβ]
  have hu : (∑ i, ‖(q i)^2‖^2) ≤ ∑ i, ‖q i‖^2 := by
    apply Finset.sum_le_sum
    intro j _
    rw [norm_pow]
    apply pow_le_pow_left₀ (sq_nonneg _)
    nlinarith [mul_nonneg (norm_nonneg (q j)) (sub_nonneg.mpr (hunit j))]
  linarith

/-- Covariance controls the third and fourth reciprocal moments by the
first two complex moments and the absolute second moment. The scaling
uses sums with multiplicity, so each squared radius has a factor `m²`. -/
theorem signed_probe_moments {m : ℕ} (q : Fin m → ℂ) (μ β : ℂ) (s : ℝ)
    (hμ : ∑ i, q i = (m:ℂ)*μ) (hβ : ∑ i, (q i)^2 = (m:ℂ)*β)
    (hs : ∑ i, ‖q i‖^2 = (m:ℝ)*s) (hunit : ∀ i, ‖q i‖ ≤ 1) :
    ‖(∑ i, (q i)^3) - (m:ℂ)*μ*β‖^2 ≤
      (m:ℝ)^2*(s-‖μ‖^2)*(s-‖β‖^2) ∧
    ‖(∑ i, (q i)^4) - (m:ℂ)*β^2‖ ≤ (m:ℝ)*(s-‖β‖^2) := by
  let t := fun j => (q j)^2
  have hμE := centered_energy q μ hμ
  rw [hs] at hμE
  have hβE := square_centered_energy q β hβ hs hunit
  constructor
  · have hfac := centered_product q t μ β hμ hβ
    change _ = (∑ i, q i*(q i)^2) - _ at hfac
    simp_rw [show ∀ x : ℂ, x*x^2=x^3 by intro x; ring] at hfac
    rw [← hfac]
    have hnorm := norm_sum_le Finset.univ (fun i => (q i-μ)*(t i-β))
    simp only [norm_mul] at hnorm
    apply (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
    apply (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖q i-μ‖) (fun i => ‖t i-β‖)).trans
    have he := mul_le_mul_of_nonneg_left hβE
      (Finset.sum_nonneg (s:=Finset.univ) (fun (i:Fin m) _ => sq_nonneg ‖q i-μ‖))
    rw [hμE] at he ⊢
    exact he.trans_eq (by ring)
  · have hfac := centered_product t t β β hβ hβ
    change _ = (∑ i, (q i)^2*(q i)^2) - _ at hfac
    simp_rw [show ∀ x : ℂ, x^2*x^2=x^4 by intro x; ring] at hfac
    rw [sq β,← mul_assoc,← hfac]
    apply (norm_sum_le Finset.univ _).trans
    simpa only [t, ← sq, norm_pow] using hβE

/-- The signed polynomial part of the logarithmic probe, bounded using only
the first complex moment, the second complex moment and the absolute second
moment. This is the reduced input used in the finite angular boxes. -/
theorem signed_probe_taylor_bound {m : ℕ} (q : Fin m → ℂ) (μ β v : ℂ) (s : ℝ)
    (hμ : ∑ i, q i = (m:ℂ)*μ) (hβ : ∑ i, (q i)^2 = (m:ℂ)*β)
    (hs : ∑ i, ‖q i‖^2 = (m:ℝ)*s) (hunit : ∀ i, ‖q i‖ ≤ 1) :
    ∑ i, (v*q i+(v*q i)^2/2+(v*q i)^3/3+(v*q i)^4/4).re ≤
      (v*((m:ℂ)*μ)+(v^2/2)*((m:ℂ)*β)+(v^3/3)*((m:ℂ)*μ*β)+
        (v^4/4)*((m:ℂ)*β^2)).re +
        ‖v^3/3‖*Real.sqrt ((m:ℝ)^2*(s-‖μ‖^2)*(s-‖β‖^2)) +
        ‖v^4/4‖*((m:ℝ)*(s-‖β‖^2)) := by
  obtain ⟨h₃,h₄⟩ := signed_probe_moments q μ β s hμ hβ hs hunit
  let X := (∑ i, (q i)^3) - (m:ℂ)*μ*β
  let Y := (∑ i, (q i)^4) - (m:ℂ)*β^2
  let main := v*((m:ℂ)*μ)+(v^2/2)*((m:ℂ)*β)+(v^3/3)*((m:ℂ)*μ*β)+(v^4/4)*((m:ℂ)*β^2)
  have he : (∑ i, (v*q i+(v*q i)^2/2+(v*q i)^3/3+(v*q i)^4/4)) =
      main + (v^3/3)*X + (v^4/4)*Y := by
    have factor (x:ℂ) : v*x+(v*x)^2/2+(v*x)^3/3+(v*x)^4/4 =
        v*x+(v^2/2)*x^2+(v^3/3)*x^3+(v^4/4)*x^4 := by ring
    simp only [factor,Finset.sum_add_distrib,← Finset.mul_sum,hμ,hβ,X,Y,main]
    ring
  have e₃ : ((v^3/3)*X).re ≤ ‖v^3/3‖*Real.sqrt ((m:ℝ)^2*(s-‖μ‖^2)*(s-‖β‖^2)) :=
    (Complex.re_le_norm ((v^3/3)*X)).trans (by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le h₃) (norm_nonneg _))
  have e₄ : ((v^4/4)*Y).re ≤ ‖v^4/4‖*((m:ℝ)*(s-‖β‖^2)) :=
    (Complex.re_le_norm ((v^4/4)*Y)).trans (by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left h₄ (norm_nonneg _))
  rw [← Complex.re_sum, he,Complex.add_re,Complex.add_re]
  exact add_le_add (add_le_add_right e₃ main.re) e₄

end Borcea
