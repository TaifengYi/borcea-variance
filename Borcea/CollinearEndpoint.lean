import Borcea.Counterexample
import Borcea.Monotonicity
import BorceaVariance.LinearAlgebra.CompressionCharpoly
import Mathlib.Analysis.Matrix.Spectrum

/-! The real-line endpoint via the Hermitian compression of the diagonal
matrix of roots. Each projected coordinate vector has the same norm. -/

namespace Borcea

open Matrix Polynomial BorceaVariance
open scoped ComplexInnerProductSpace

private theorem eigenvalue_of_residual {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (v : EuclideanSpace ℂ (Fin n)) (hv : v ≠ 0)
    (a r : ℝ) (hr : 0 ≤ r)
    (h : ‖A.toEuclideanLin v - (a : ℂ) • v‖ ≤ r * ‖v‖) :
    ∃ j, |hA.eigenvalues j - a| ≤ r := by
  classical
  let B := hA.eigenvectorBasis
  let e := A.toEuclideanLin v - (a : ℂ) • v
  have eqn (j : Fin n) : ⟪B j, e⟫ =
      ((hA.eigenvalues j - a : ℝ) : ℂ) * ⟪B j, v⟫ := by
    have eig : A.toEuclideanLin (B j) = (hA.eigenvalues j : ℂ) • B j := by
      ext i
      change (A *ᵥ ⇑(hA.eigenvectorBasis j)) i = (hA.eigenvalues j : ℂ) * _
      exact congrFun (hA.mulVec_eigenvectorBasis j) i
    dsimp only [e]
    rw [inner_sub_right, ← (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA) (B j) v,
      eig, inner_smul_left, inner_smul_right]
    push_cast
    simp [sub_mul]
  have pos : ∃ j, 0 < ‖⟪B j, v⟫‖ ^ 2 := by
    by_contra! hzero
    have hz (j) := le_antisymm (hzero j) (sq_nonneg _)
    have hh := B.sum_sq_norm_inner_right v
    simp_rw [hz] at hh
    simp only [Finset.sum_const_zero] at hh
    exact (sq_pos_of_pos (norm_pos_iff.mpr hv)).ne' hh.symm
  obtain ⟨j, hj⟩ := pos
  by_contra! hout
  have hm (k : Fin n) : r ^ 2 < |hA.eigenvalues k - a| ^ 2 :=
    pow_lt_pow_left₀ (hout k) hr (by decide)
  have hs := Finset.sum_lt_sum (s := Finset.univ)
    (f := fun k => r^2 * ‖⟪B k, v⟫‖^2)
    (g := fun k => |hA.eigenvalues k - a|^2 * ‖⟪B k, v⟫‖^2)
    (fun k _ => mul_le_mul_of_nonneg_right (hm k).le (sq_nonneg _))
    ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_right (hm j) hj⟩
  have term (k : Fin n) : ‖⟪B k,e⟫‖^2 =
      |hA.eigenvalues k-a|^2 * ‖⟪B k,v⟫‖^2 := by
    rw [eqn, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  simp_rw [← term] at hs
  rw [← Finset.mul_sum, B.sum_sq_norm_inner_right, B.sum_sq_norm_inner_right] at hs
  exact hs.not_ge (by simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg e) h 2)

private noncomputable def projectedCoordinate {n : ℕ} (j : Fin n) :
    EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun k => uniformProjection n k j)

private theorem projected_norm_eq {n : ℕ} (i j : Fin n) :
    ‖projectedCoordinate i‖ = ‖projectedCoordinate j‖ := by
  classical
  have h (k : Fin n) : ‖projectedCoordinate k‖^2 =
      ‖1-(n:ℂ)⁻¹‖^2 + (n-1:ℕ) * ‖(n:ℂ)⁻¹‖^2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    change ‖uniformProjection n k k‖^2 +
      ∑ t ∈ Finset.univ.erase k, ‖uniformProjection n t k‖^2 = _
    have ht : ∀ t ∈ Finset.univ.erase k, ‖uniformProjection n t k‖^2 = ‖(n:ℂ)⁻¹‖^2 := by
      intro t ht
      simp [uniformProjection, (Finset.mem_erase.mp ht).1]
    rw [Finset.sum_congr rfl ht]
    simp [uniformProjection]
  nlinarith only [h i, h j, norm_nonneg (projectedCoordinate i), norm_nonneg (projectedCoordinate j)]

private theorem compression_residual {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) (i : Fin n) (c : ℂ) :
    let P := uniformProjection n
    let A := P * diagonal z * P
    ‖A.toEuclideanLin (projectedCoordinate i) - z i • projectedCoordinate i‖ ≤
      ((∑ j, dist (z j) c) / (n:ℝ)) * ‖projectedCoordinate i‖ := by
  classical
  let P := uniformProjection n
  let A := P * diagonal z * P
  let v : Fin n → EuclideanSpace ℂ (Fin n) := projectedCoordinate
  have hnC : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have proj (k) : (P *ᵥ (⇑(v i))) k = P k i := by
    exact congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M k i) (uniformProjection_idempotent hn)
  have heq : (n:ℂ) • (A.toEuclideanLin (v i) - z i • v i) = -∑ j, (z j-c) • v j := by
    ext k
    change (n:ℂ) * ((A *ᵥ (⇑(v i))) k - z i * P k i) = _
    have act : (A *ᵥ (⇑(v i))) k = ∑ j, P k j * (z j * P j i) := by
      dsimp only [A]
      rw [← mulVec_mulVec, ← mulVec_mulVec]
      change (∑ j, P k j * ((diagonal z *ᵥ _) j)) = _
      simp only [mulVec_diagonal, proj]
    rw [act]
    change _ = -(∑ j, (z j - c) • v j) k
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    change _ = -∑ j, (z j-c)*P k j
    have point (j) : P k j * (z j * P j i) =
        (if j=i then P k i*z i else 0) - (n:ℂ)⁻¹ * (z j*P k j) := by
      change P k j * (z j * ((if j=i then 1 else 0)-(n:ℂ)⁻¹)) = _
      split_ifs with h <;> first | subst j; ring | ring
    simp_rw [point]
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ← Finset.mul_sum]
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, show ∑ j, P k j = 0 from
      uniformProjection_row_sum hn k, mul_zero, sub_zero]
    field_simp
    ring
  have hh := congrArg norm heq
  rw [norm_smul, Complex.norm_natCast, norm_neg] at hh
  have hs := norm_sum_le Finset.univ (fun j => (z j-c) • v j)
  simp_rw [norm_smul, show ∀ j, ‖v j‖ = ‖v i‖ from fun j => projected_norm_eq j i,
    ← dist_eq_norm, ← Finset.sum_mul] at hs
  change ‖A.toEuclideanLin (v i) - z i • v i‖ ≤ _
  rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast hn : (0:ℝ)<n), mul_comm _ (n:ℝ)]
  exact hh.le.trans hs

private theorem real_mark_away {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) (i : Fin n)
    (c : ℂ) (r : ℝ) (hr : (∑ j, dist (x j : ℂ) c) / (n:ℝ) = r) (ha : r < |x i|) :
    ∃ w : ℂ, (rootPoly (fun j => (x j : ℂ))).derivative.eval w = 0 ∧ dist (x i : ℂ) w ≤ r := by
  classical
  let z (j : Fin n) : ℂ := x j
  let P := uniformProjection n
  let A := P * diagonal z * P
  have hn0 : 0 < n := by omega
  have hP : P.IsHermitian := by
    ext j k
    simp [P, uniformProjection, conjTranspose_apply, eq_comm]
  have hD : (diagonal z).IsHermitian := by
    apply isHermitian_diagonal_of_self_adjoint
    funext j
    simp [z]
  have hA : A.IsHermitian := by
    simpa only [hP.eq] using isHermitian_conjTranspose_mul_mul P hD
  have hv : projectedCoordinate i ≠ 0 := by
    intro hz
    have he := congrArg (fun u : EuclideanSpace ℂ (Fin n) => u i) hz
    have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hinv : ((n:ℝ)⁻¹) < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have he' := congrArg Complex.re he
    change ((if i=i then (1:ℂ) else 0) - (n:ℂ)⁻¹).re = 0 at he'
    simp at he'
    linarith
  have hres := compression_residual hn0 z i c
  change ‖A.toEuclideanLin _ - (x i:ℂ) • _‖ ≤ _ at hres
  change (∑ j, dist (z j) c) / (n:ℝ) = r at hr
  rw [hr] at hres
  obtain ⟨j,hj⟩ := eigenvalue_of_residual hA (projectedCoordinate i) hv (x i) r
    (by rw [← hr]; positivity) hres
  let w := hA.eigenvalues j
  have hw : w ≠ 0 := by
    intro h
    change |w-x i| ≤ r at hj
    simp [h] at hj
    exact ha.not_ge hj
  have hchar : A.charpoly.eval (w:ℂ) = 0 := by
    rw [hA.charpoly_eq, Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [w]
  have hpoly : A.charpoly = C ((n:ℂ)⁻¹) * X * (rootPoly z).derivative := by
    change (P * diagonal z * P).charpoly = _
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, show P*P=P from uniformProjection_idempotent hn0]
    exact projection_diagonal_charpoly hn0 z
  rw [hpoly] at hchar
  have hnC : (n:ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  refine ⟨(w:ℂ), ?_, ?_⟩
  · simpa [Polynomial.eval_mul, hnC, hw] using hchar
  · rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    exact hj

theorem real_rooted_endpoint {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ)
    (i : Fin n) : MarkedBound 1 (fun j => (x j : ℂ)) i := by
  intro c
  simp only [Real.rpow_one]
  let r := (∑ j, dist (x j : ℂ) c) / (n:ℝ)
  let b := x i + r + 1
  let y (j : Fin n) := x j-b
  have hdist (j : Fin n) : dist (y j : ℂ) (c-b) = dist (x j : ℂ) c := by
    simp [y]
  have hr : 0 ≤ r := by dsimp [r]; positivity
  obtain ⟨w,hw,hd⟩ := real_mark_away hn y i (c-b) r (by simp only [hdist]; rfl)
    (by dsimp only [y,b]; rw [abs_of_nonpos (by linarith)]; linarith)
  refine ⟨w+b, ?_, ?_⟩
  · have he := derivative_eval_affine (fun j => (x j:ℂ)) 1 (b:ℂ) (w+b)
    simpa [y] using he.symm.trans (by simpa [y] using hw)
  · change dist (x i : ℂ) (w+b) ≤ r
    rw [← dist_sub_right _ _ (b:ℂ)]
    simpa [y] using hd

/-- Every marked root of a collinear configuration satisfies the first-variance
bound and hence every higher-exponent bound, in every degree. -/
theorem collinear_markedBound {n : ℕ} (hn : 2 ≤ n) (o k : ℂ) (x : Fin n → ℝ)
    (i : Fin n) {p : ℝ} (hp : 1 ≤ p) :
    MarkedBound p (fun j => o+k*(x j:ℂ)) i := by
  refine MarkedBound.mono (p := 1) ?_ zero_lt_one hp
  intro c
  simp only [Real.rpow_one]
  by_cases hk : k = 0
  · subst k
    refine ⟨o, ?_, by simp; positivity⟩
    simp [rootPoly, Polynomial.derivative_pow, show n-1≠0 by omega]
  · let d := (c-o)/k
    obtain ⟨w,hw,hd⟩ := real_rooted_endpoint hn x i d
    simp only [Real.rpow_one] at hd
    refine ⟨o+k*w, ?_, ?_⟩
    · have he := derivative_eval_affine (fun j => (x j:ℂ)) k (-o/k) w
      have aff (u : ℂ) : k*(u- -o/k) = o+k*u := by field_simp; ring
      simp_rw [aff] at he
      rw [he,hw,mul_zero]
    · have hc : c = o+k*d := by dsimp [d]; field_simp; ring
      have dist_eq (u v : ℂ) : dist (o+k*u) (o+k*v) = ‖k‖ * dist u v := by
        rw [dist_eq_norm, show o+k*u-(o+k*v)=k*(u-v) by ring, norm_mul, dist_eq_norm]
      conv_rhs => rw [hc]
      simp only [dist_eq, ← Finset.mul_sum, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hd (norm_nonneg _)

end Borcea
