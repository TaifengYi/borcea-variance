import Borcea.ExteriorPositive
import Borcea.Exterior
import Borcea.Counterexample

namespace Borcea

open Polynomial

private theorem reciprocal_real_sum (s : Multiset ℂ) (a : ℂ) :
    (s.map (fun x => ((a-x)⁻¹).re)).sum = ((s.map (fun x => 1/(a-x))).sum).re := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih => simp only [Multiset.map_cons,Multiset.sum_cons,Complex.add_re,ih]; simp only [one_div]

/-- The real first trace at a simple marked root. The critical sum is twice
the sum over all unmarked ordinary occurrences. -/
theorem marked_first_real_trace {n : ℕ} (z : Fin n → ℂ) (i : Fin n)
    (hsimple : (rootPoly z).derivative.eval (z i) ≠ 0) :
    ((rootPoly z).derivative.roots.map (fun w => ((z i-w)⁻¹).re)).sum =
      2*∑ j ∈ Finset.univ.erase i, ((z i-z j)⁻¹).re := by
  classical
  let a := z i
  let D := (rootPoly z).derivative
  let s := (Finset.univ : Finset (Fin n)).erase i
  let Q : Polynomial ℂ := ∏ j ∈ s, (X-C (z j))
  have hP : rootPoly z = (X-C a)*Q :=
    (Finset.mul_prod_erase Finset.univ (fun j => X-C (z j)) (Finset.mem_univ i)).symm
  have hd : D.eval a = Q.eval a := by simp [D,hP,derivative_mul]
  have hd' : D.derivative.eval a = 2*Q.derivative.eval a := by simp [D,hP,derivative_mul,two_mul]
  have hq : Q.eval a ≠ 0 := hd ▸ hsimple
  have hv : Q.eval a = ∏ j ∈ s, (a-z j) := by simp [Q,eval_prod]
  have havoid (j : Fin n) (hj : j ∈ s) : a - z j ≠ 0 := by
    intro e
    exact hq (hv.trans (Finset.prod_eq_zero hj e))
  have hf := derivative_unmarked s z a havoid
  change Q.derivative.eval a = _ at hf
  rw [← hv] at hf
  have tr : (D.roots.map (fun w => 1/(a-w))).sum = 2*∑ j ∈ s, (a-z j)⁻¹ := by
    rw [← (IsAlgClosed.splits D).eval_derivative_div_eval_of_ne_zero hsimple,hd,hd',hf]
    field_simp
  rw [reciprocal_real_sum]
  change ((D.roots.map (fun w => 1/(a-w))).sum).re = _
  rw [tr]
  simp [two_mul,Complex.re_sum,s,a]

private theorem ordinary_projection_without_forward {a : ℝ} (ha : 6 ≤ a)
    (z : ℂ) (hz : (a:ℂ)-z ≠ 0)
    (hn : z.re ≤ a ∨ 5/4 ≤ ‖(a:ℂ)-z‖) :
    1 - (29/30)*‖z‖ ≤ a*(((a:ℂ)-z)⁻¹).re := by
  have hac : ‖(a:ℂ)‖ = a := by simp [abs_of_nonneg (by linarith : 0 ≤ a)]
  have htri := norm_sub_norm_le (a:ℂ) z
  rw [hac] at htri
  by_cases hsmall : ‖z‖ ≤ 2
  · have hgap : 4 ≤ ‖(a:ℂ)-z‖ := by linarith
    have hlow := (abs_le.mp (Complex.abs_re_le_norm (z/((a:ℂ)-z)))).1
    rw [norm_div] at hlow
    have hb : ‖z‖ / ‖(a:ℂ)-z‖ ≤ ‖z‖/4 :=
      div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hgap
    have he : (a:ℂ)*((a:ℂ)-z)⁻¹ = 1 + z/((a:ℂ)-z) := by field_simp; ring
    have hr := congrArg Complex.re he
    simp only [Complex.add_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero] at hr
    linarith [norm_nonneg z]
  by_cases hfront : z.re ≤ a
  · have hp : 0 ≤ (((a:ℂ)-z)⁻¹).re := by
      rw [Complex.inv_re,Complex.sub_re,Complex.ofReal_re]
      exact div_nonneg (sub_nonneg.mpr hfront) (Complex.normSq_nonneg _)
    linarith [mul_nonneg (by linarith : 0≤a) hp]
  · have hrad : a ≤ ‖z‖ := (le_of_not_ge hfront).trans (Complex.re_le_norm z)
    have hg : 5/4 ≤ ‖(a:ℂ)-z‖ := hn.resolve_left hfront
    have hv := (abs_le.mp (Complex.abs_re_le_norm (((a:ℂ)-z)⁻¹))).1
    rw [norm_inv] at hv
    have hi : ‖(a:ℂ)-z‖⁻¹ ≤ 4/5 := by
      rw [inv_eq_one_div,div_le_iff₀ (norm_pos_iff.mpr hz)]; linarith
    nlinarith only [ha,hrad,mul_le_mul_of_nonneg_left
      (show -(4/5:ℝ) ≤ (((a:ℂ)-z)⁻¹).re by linarith) (by linarith : 0≤a)]

/-- In the radial exterior, any failure forces an ordinary zero strictly
in front of the mark, at distance less than 5/4. -/
theorem exterior_forward_companion {n : ℕ} (hn : 2 ≤ n)
    (z : Fin n → ℂ) (i : Fin n) {a : ℝ} (ha : 6 ≤ a) (hmark : z i = (a:ℂ))
    (hK : 350 ≤ ((n:ℝ)-1)/a) (ht : ∑ j, ‖z j‖ = n)
    (hout : ∀ w, (rootPoly z).derivative.eval w = 0 → 1 < dist (z i) w) :
    ∃ j, a < (z j).re ∧ dist (z i) (z j) < 5/4 := by
  classical
  by_contra! hnone
  have hsimple : (rootPoly z).derivative.eval (z i) ≠ 0 := by
    intro h; have hh := hout (z i) h; rw [dist_self] at hh; linarith
  let s := (Finset.univ : Finset (Fin n)).erase i
  have ha0 : 0 < a := by linarith
  have hac : ‖(a:ℂ)‖ = a := by simp [abs_of_pos ha0]
  have hs : a + ∑ j ∈ s, ‖z j‖ = (n:ℝ) := by
    have h := (Finset.add_sum_erase Finset.univ (fun j => ‖z j‖) (Finset.mem_univ i)).trans ht
    rwa [hmark,hac] at h
  have hpoint (j : Fin n) (hj : j ∈ s) := ordinary_projection_without_forward ha (z j)
    (show (a:ℂ)-z j ≠ 0 by
      intro e
      apply hsimple
      rw [derivative_eval_mark,hmark]
      exact Finset.prod_eq_zero hj e)
    (show (z j).re ≤ a ∨ 5/4 ≤ ‖(a:ℂ)-z j‖ by
      by_cases h : (z j).re ≤ a
      · exact Or.inl h
      · exact Or.inr (by simpa only [hmark,dist_eq_norm] using hnone j (lt_of_not_ge h)))
  have hbudget := Finset.sum_le_sum hpoint
  simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,← Finset.mul_sum]
    at hbudget
  have hcard : (s.card:ℝ) = (n:ℝ)-1 := by simp [s,Nat.cast_sub (by omega : 1 ≤ n)]
  rw [hcard] at hbudget
  have hcrit := marked_first_real_trace z i hsimple
  rw [hmark] at hcrit
  obtain ⟨w,hw,hd⟩ := exterior_positive_drift hn z i ha hmark hK ht (by
    rw [hcrit]
    change ((n:ℝ)-1)/a/40 ≤ 2*∑ j ∈ s, (((a:ℂ)-z j)⁻¹).re
    rw [div_div,div_le_iff₀ (mul_pos ha0 (by norm_num))]
    nlinarith only [hbudget,hs,ha,Nat.cast_nonneg (α:=ℝ) n])
  exact (hout w hw).not_ge hd

/-- At a local maximum of distance to a geometric median, the full marked
bound holds in the exterior interval [6σ₁, (n−1)σ₁/350]. It suffices to
compare ordinary zeros in the open disk of radius 5σ₁/4 about the mark. -/
theorem markedBound_exterior_local_maximum {n : ℕ} (hn : 2 ≤ n)
    (z : Fin n → ℂ) (i : Fin n) (c : ℂ) {r : ℝ} (hr : 0 < r)
    (hm : ∀ d : ℂ, (∑ j, dist (z j) c) ≤ ∑ j, dist (z j) d)
    (ht : ∑ j, dist (z j) c = (n:ℝ)*r)
    (ha : 6*r ≤ dist (z i) c) (hK : 350*dist (z i) c ≤ ((n:ℝ)-1)*r)
    (hloc : ∀ j, dist (z i) (z j) < (5/4)*r → dist (z j) c ≤ dist (z i) c)
    {p : ℝ} (hp : 1 ≤ p) : MarkedBound p z i := by
  apply MarkedBound.mono (p:=1) _ zero_lt_one hp
  obtain ⟨y,k,hk,hy,hmark,htotal,_,hscale⟩ := normalize_at_mark_affine z i c hr ht hm
  let a := dist (z i) c/r
  have ha' : 6 ≤ a := (le_div_iff₀ hr).mpr ha
  have hK' : 350 ≤ ((n:ℝ)-1)/a := by
    apply (le_div_iff₀ (by linarith : 0<a)).mpr
    dsimp only [a]; rw [← mul_div_assoc,div_le_iff₀ hr]; exact hK
  have hnorm (j : Fin n) : ‖y j‖ = dist (z j) c/r := by
    simpa only [hy,sub_self,mul_zero,dist_zero_right] using hscale (z j) c
  obtain ⟨ξ,hξ,hd⟩ : ∃ ξ, (rootPoly y).derivative.eval ξ = 0 ∧ dist (y i) ξ ≤ 1 := by
    by_contra! hfail
    obtain ⟨j,hfront,hclose⟩ := exterior_forward_companion hn y i ha' hmark hK' htotal hfail
    rw [hy,hscale,div_lt_iff₀ hr] at hclose
    have hrad := div_le_div_of_nonneg_right (hloc j hclose) hr.le
    rw [← hnorm] at hrad
    exact hfront.not_ge ((Complex.re_le_norm _).trans hrad)
  let w := ξ/k+c
  have hw : k*(w-c) = ξ := by simp [w,hk,mul_comm k]
  have hid := derivative_eval_affine z k c w
  rw [← hy,hw,hξ] at hid
  have hroot := (mul_eq_zero.mp hid.symm).resolve_left (pow_ne_zero _ hk)
  rw [hy,← hw,hscale,div_le_iff₀ hr,one_mul] at hd
  intro d
  refine ⟨w,hroot,?_⟩
  simp only [Real.rpow_one]
  apply hd.trans ((le_div_iff₀ (by exact_mod_cast (show 0<n by omega) : 0 < (n:ℝ))).mpr ?_)
  rw [mul_comm,← ht]
  exact hm d

end Borcea