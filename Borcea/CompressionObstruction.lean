import Borcea.Analytic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation

namespace Borcea
open Polynomial

private lemma octagon_polynomial {ζ : ℂ} (hp : IsPrimitiveRoot ζ 8) :
    rootPoly (fun j : Fin 8 => ζ ^ j.val) = X^8-1 := by
  have hf := (IsAlgClosed.splits (X^8-1 : Polynomial ℂ)).eq_prod_roots_of_monic
    (by simpa using monic_X_pow_sub_C (1:ℂ) (by decide : 8 ≠ 0))
  have hroots : (X^8-1 : Polynomial ℂ).roots = (Multiset.range 8).map (ζ ^ ·) := by
    simpa [nthRoots] using hp.nthRoots_eq (one_pow 8 : (1:ℂ)^8 = 1)
  rw [hroots,Multiset.map_map] at hf
  rw [rootPoly, Fin.prod_univ_eq_prod_range (fun k => X-C (ζ^k)) 8]
  exact hf.symm

/-- In degree eight, increasing the q-moment while preserving the centroid,
quadratic moment and marked value can destroy the critical-point-free disk.
The two root sets are the regular octagon and a centered real tuple with a
repeated mark. -/
theorem compression_can_destroy_marked_disk {q : ℝ} (hq : 2 < q) :
    ∃ z : Fin 8 → ℂ, ∃ y : Fin 8 → ℝ,
      z 0 = 1 ∧ y 0 = 1 ∧ (∑ j, z j) = 0 ∧ (∑ j, y j) = 0 ∧
      (∑ j, ‖z j‖^2) = 8 ∧ (∑ j, (y j)^2) = 8 ∧
      (∑ j, ‖z j‖^q) < ∑ j, |y j|^q ∧
      (∀ w, (rootPoly z).derivative.eval w = 0 → dist (z 0) w = 1) ∧
      (rootPoly (fun j => (y j : ℂ))).derivative.eval (y 0 : ℂ) = 0 := by
  classical
  let ζ := Complex.exp (2*Real.pi*Complex.I / 8)
  have hp : IsPrimitiveRoot ζ 8 := by simpa [ζ] using Complex.isPrimitiveRoot_exp 8 (by decide)
  let z (j : Fin 8) := ζ ^ j.val
  let R := Real.sqrt 2
  let y : Fin 8 → ℝ := ![1,1,-1,-1,0,0,R,-R]
  have hR : 1 < R := by
    have he := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    dsimp [R]; nlinarith [Real.sqrt_nonneg 2]
  have hR2 : R^2 = 2 := Real.sq_sqrt (by norm_num)
  have hq' : R^2 < R^q := by
    simpa only [Real.rpow_two] using Real.rpow_lt_rpow_of_exponent_lt hR hq
  have hn (j : Fin 8) : ‖z j‖ = 1 := by simp [z,norm_pow,hp.norm'_eq_one (by decide)]
  have hm : z 0 = 1 := by simp [z]
  refine ⟨z,y,hm,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [show (∑ j, z j) = ∑ k ∈ Finset.range 8, ζ^k from
      Fin.sum_univ_eq_sum_range (ζ^·) 8]
    exact hp.geom_sum_eq_zero (by decide)
  · simp [y,Fin.sum_univ_succ]
  · simp [hn]
  · norm_num [y,Fin.sum_univ_succ,hR2]
  · simp [hn,y,Fin.sum_univ_succ,Real.zero_rpow (by linarith : q ≠ 0),abs_of_pos
      (show 0 < R by linarith)]
    linarith
  · intro w hw
    change (rootPoly (fun j : Fin 8 => ζ^j.val)).derivative.eval w = 0 at hw
    rw [octagon_polynomial hp] at hw
    norm_num [derivative_X_pow] at hw
    simp [hm,hw]
  · rw [derivative_eval_mark (fun j => (y j : ℂ)) 0]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨(by decide : (1 : Fin 8) ≠ 0),Finset.mem_univ _⟩)
      (by change (1:ℂ)-1=0; ring)

end Borcea
