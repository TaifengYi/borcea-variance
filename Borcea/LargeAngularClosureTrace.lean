import Borcea.LargeAngularClosureDrift
import Borcea.CriticalMoments

namespace Borcea
open BorceaVariance

/-- Signed trace estimate from the first-variance small-mark continuation.
The term measured at the actual derivative roots retains the full trace loss.
The second conclusion is the reciprocal quadratic moment test for each
dyadic derivative band. -/
theorem EndpointViolation.small_signed_trace {m : ℕ} (hm : 1 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : a ≤ 1) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots) :
    let q := reciprocalFamily a ζ
    let D := ‖(rootPoly z).derivative.eval (z i)‖/((m:ℝ)+1)
    0 ≤ (m:ℝ)-(∑ j, ‖ζ j‖) ∧
    (m:ℝ)-(∑ j, ‖ζ j‖)+(1-a)*Real.log D ≤ (m:ℝ)*(1-factorMean q a 1) ∧
    (m:ℝ)*(1-secondMoment q) ≤ 2*Real.log D := by
  let q := reciprocalFamily a ζ
  let d (j : Fin m) := ‖(a:ℂ)-ζ j‖
  let f (j : Fin m) := ‖1-(a:ℂ)*q j‖
  have hmR : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have hp := v.radius_pos
  have hfar (j : Fin m) : 1 < d j := by
    have hh : ζ j ∈ (rootPoly z).derivative.roots := by rw [← hζ]; simp [List.mem_ofFn]
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hh)
  have dp (j : Fin m) : 0<d j := zero_lt_one.trans (hfar j)
  have qi (j : Fin m) : ‖q j‖ = (d j)⁻¹ := norm_inv _
  have hf (j : Fin m) : 1-a ≤ f j := by
    have he := norm_sub_norm_le (1:ℂ) ((a:ℂ)*q j)
    simp only [norm_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le] at he
    have hh := mul_le_mul_of_nonneg_left ((qi j).trans_le
      (inv_le_one_of_one_le₀ (hfar j).le)) hp.le
    exact (show 1-a ≤ 1-a*‖q j‖ by linarith only [hh]).trans he
  have hprod (j : Fin m) : f j*d j=‖ζ j‖ := by
    have hne : (a:ℂ)-ζ j ≠ 0 := norm_pos_iff.mp (dp j)
    have he : (1-(a:ℂ)*q j)*((a:ℂ)-ζ j) = -ζ j := by
      dsimp [q,reciprocalFamily]; field_simp; ring
    dsimp only [f,d]; rw [← norm_mul,he,norm_neg]
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun (j : Fin m) _ =>
    calc
      (1-a)*Real.log (d j) ≤ (1-a)*(d j-1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (dp j)) (sub_nonneg.mpr ha)
      _ ≤ f j*(d j-1) := mul_le_mul_of_nonneg_right (hf j) (sub_nonneg.mpr (hfar j).le)
      _ = ‖ζ j‖-f j := by rw [mul_sub,hprod,mul_one])
  simp only [← Finset.mul_sum,Finset.sum_sub_distrib] at hsum
  have hder : ‖(rootPoly z).derivative.eval (z i)‖/((m:ℝ)+1) = ∏ j, d j := by
    rw [norm_derivative_eq_critical_product,v.mark_eq,← hζ]
    simp [d,dist_eq_norm,List.prod_ofFn,Function.comp_def,mul_div_cancel_left₀ _ (by positivity : (m:ℝ)+1 ≠ 0)]
  have hlog : Real.log (∏ j, d j) = ∑ j, Real.log (d j) :=
    Real.log_prod (fun j _ => (dp j).ne')
  have htr := critical_convex_average (by omega : 2 ≤ m+1) z
    (convexOn_norm (convex_univ : Convex ℝ (Set.univ : Set ℂ)))
    (fun _ => Set.mem_univ _) (Set.mem_univ _) norm_zero
  rw [v.total,div_self (by positivity),← hζ] at htr
  simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,Multiset.map_coe,Multiset.sum_coe,
    List.map_ofFn,List.sum_ofFn,Function.comp_def] at htr
  have hfEq : (m:ℝ)*factorMean q a 1=∑ j, f j := by
    simp [factorMean,f,mul_div_cancel₀ _ hmR.ne']
  have hquad (j : Fin m) : 1-‖q j‖^2 ≤ 2*Real.log (d j) := by
    have h := Real.log_le_sub_one_of_pos (sq_pos_of_pos (inv_pos.mpr (dp j)))
    rw [Real.log_pow,Real.log_inv] at h
    rw [qi]; linarith
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hquad j)
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,← Finset.mul_sum,sum_sq_eq_card_mul_secondMoment (by omega : 0<m) q] at hs
  dsimp only
  rw [hder,hlog]
  exact ⟨sub_nonneg.mpr ((div_le_one hmR).mp htr),by linarith only [hsum,hfEq],
    by linarith only [hs]⟩

end Borcea
