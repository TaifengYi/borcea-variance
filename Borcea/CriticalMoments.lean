import Borcea.Definitions
import BorceaVariance.Schoenberg
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! Critical-point majorization used in both manuscript arguments. The
compression characteristic polynomial and first-column Schur reduction are
from Teng Zhang's `BorceaVariance` project, pinned in the Lake manifest. -/

namespace Borcea

open Matrix Polynomial BorceaVariance
open scoped Matrix ComplexConjugate

private lemma col_norms {ι κ : Type*} [Fintype ι] (B : Matrix ι κ ℂ) (j : κ) :
    (Bᴴ*B) j j = ((∑ i, ‖B i j‖^2 : ℝ) : ℂ) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Complex.ofReal_sum]

private lemma row_norms {ι κ : Type*} [Fintype κ] (B : Matrix ι κ ℂ) (i : ι) :
    (B*Bᴴ) i i = ((∑ j, ‖B i j‖^2 : ℝ) : ℂ) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_sum]

private lemma rotated_row {ι : Type*} {m : ℕ} (B : Matrix ι (Fin m) ℂ)
    (U : Matrix (Fin m) (Fin m) ℂ) (hu : U*Uᴴ = 1) (i : ι) :
    ∑ j, ‖(B*U) i j‖^2 = ∑ j, ‖B i j‖^2 := by
  apply Complex.ofReal_injective
  rw [← row_norms, ← row_norms, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc U, hu, Matrix.one_mul]

private lemma spectral_jensen {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Set ℂ} {f : ℂ → ℝ} (hf : ConvexOn ℝ S f) (z : ι → ℂ) (hz : ∀ i, z i ∈ S)
    {m : ℕ} (B : Matrix ι (Fin m) ℂ) (hB : Bᴴ*B = 1) :
    (((Bᴴ * diagonal z * B).charpoly.roots.map f).sum) ≤
      ∑ i, (∑ j, ‖B i j‖^2) * f (z i) := by
  classical
  induction m with
  | zero => simp [Matrix.charpoly_isEmpty]
  | succ m ih =>
    let A := Bᴴ * diagonal z * B
    let a := EuclideanSpace.basisFun (Fin (m+1)) ℂ
    let F := Matrix.toEuclideanLin A
    obtain ⟨μ,b,hb⟩ := exists_orthonormal_eigenbasis_first
      (by simp : Module.finrank ℂ (EuclideanSpace ℂ (Fin (m+1))) = m+1) F
    let U := a.toBasis.toMatrix b
    let T := LinearMap.toMatrix b.toBasis b.toBasis F
    let V := B*U
    have hA : LinearMap.toMatrix a.toBasis a.toBasis F = A :=
      LinearMap.toMatrix_toLin _ _ _
    have hU : U*Uᴴ = 1 := a.toMatrix_orthonormalBasis_self_mul_conjTranspose b
    have hU' : Uᴴ*U = 1 := mul_eq_one_comm.mp hU
    have hT : T = Uᴴ*A*U := by
      dsimp [T,U]; rw [orthonormal_change_matrix a b F, hA]
    have hV : Vᴴ*V = 1 := by
      dsimp [V]; rw [Matrix.conjTranspose_mul]
      calc
        _ = Uᴴ*(Bᴴ*B)*U := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hB, Matrix.mul_one, hU']
    have hTV : T = Vᴴ * diagonal z * V := by
      rw [hT]; dsimp [A,V]; rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    have hchar : T.charpoly = A.charpoly := by
      rw [hT, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU, one_mul]
    have hcol := eigenbasis_first_column F b μ hb
    have hpoly := first_column_charpoly T μ hcol
    let W : Matrix ι (Fin m) ℂ := V.submatrix id Fin.succ
    have hW : Wᴴ*W = 1 := by
      ext i j
      change (Vᴴ*V) i.succ j.succ = _
      simp [hV, Matrix.one_apply]
    have hsub : T.submatrix Fin.succ Fin.succ = Wᴴ*diagonal z*W := by
      rw [hTV]; rfl
    have hm : μ = ∑ i, ‖V i 0‖^2 • z i := by
      have h00 : T 0 0 = μ := by simpa using hcol 0
      rw [← h00, hTV, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.star_def,
        Complex.real_smul, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
      ring
    have mass : ∑ i, ‖V i 0‖^2 = 1 := by
      apply Complex.ofReal_injective
      rw [← col_norms, hV]; simp
    have hmu := hf.map_sum_le (t := Finset.univ)
      (fun i _ => sq_nonneg ‖V i 0‖) mass (fun i _ => hz i)
    simp only [← hm, smul_eq_mul] at hmu
    change (A.charpoly.roots.map f).sum ≤ _
    rw [← hchar, hpoly, roots_mul ((monic_X_sub_C μ).mul (Matrix.charpoly_monic _)).ne_zero,
      roots_X_sub_C, Multiset.map_add, Multiset.sum_add, Multiset.map_singleton,
      Multiset.sum_singleton, hsub]
    refine (add_le_add hmu (ih W hW)).trans (le_of_eq ?_)
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← add_mul, ← rotated_row B U hU i, Fin.sum_univ_succ]
    rfl

/-- For a convex cost vanishing at zero, its average over critical points is
bounded by its average over ordinary roots. Convexity is needed only on a set
containing the listed roots and zero. -/
theorem critical_convex_average {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ)
    {S : Set ℂ} {f : ℂ → ℝ} (hf : ConvexOn ℝ S f) (hz : ∀ i, z i ∈ S)
    (hzero : (0 : ℂ) ∈ S) (hf0 : f 0 = 0) :
    (((rootPoly z).derivative.roots.map f).sum) / (n-1 : ℝ) ≤
      (∑ i, f (z i)) / (n : ℝ) := by
  classical
  have hn' : 0 < n := by omega
  have hnR : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn'.ne'
  let P := uniformProjection n
  let Q := 1-P
  let B := fromRows P Q
  let y : Fin n ⊕ Fin n → ℂ := Sum.elim z (fun _ => 0)
  have herm : Pᴴ = P := by
    ext i j; simp [P, uniformProjection, Matrix.conjTranspose_apply, eq_comm]
  have idem : P*P=P := uniformProjection_idempotent hn'
  have hermQ : Qᴴ = Q := by simp [Q, herm]
  have iso : Bᴴ*B=1 := by
    rw [show B = fromRows P Q from rfl, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      fromCols_mul_fromRows, herm, hermQ]
    dsimp [Q]; noncomm_ring [idem]
  have diag_y : diagonal y = fromBlocks (diagonal z) 0 0 0 := by
    ext (i|i) (j|j) <;> simp [diagonal_apply, y]
  have comp : Bᴴ*diagonal y*B = P*diagonal z*P := by
    rw [show B = fromRows P Q from rfl, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      diag_y, fromCols_mul_fromBlocks, fromCols_mul_fromRows, herm]
    simp
  have hy : ∀ i, y i ∈ S := by rintro (i|i); exact hz i; exact hzero
  have spec := spectral_jensen hf y hy B iso
  rw [comp, Matrix.charpoly_mul_comm (P*diagonal z), ← Matrix.mul_assoc,
    idem, projection_diagonal_charpoly hn', mul_assoc] at spec
  have hd : (rootPoly z).derivative ≠ 0 := by
    intro he
    have hh := Polynomial.natDegree_derivative (rootPoly z)
    rw [he, natDegree_zero] at hh
    have := (show (rootPoly z).natDegree = n by simp [rootPoly])
    omega
  change (((C ((n:ℂ)⁻¹) * (X * (rootPoly z).derivative)).roots.map f).sum) ≤ _ at spec
  rw [roots_C_mul _ (inv_ne_zero hnC), roots_mul (mul_ne_zero X_ne_zero hd),
    roots_X, Multiset.map_add, Multiset.sum_add, Multiset.map_singleton,
    Multiset.sum_singleton, hf0, zero_add] at spec
  have rows (i : Fin n) : ∑ j, ‖P i j‖^2 = 1-(n:ℝ)⁻¹ := by
    apply Complex.ofReal_injective
    rw [← row_norms, herm, idem]
    simp [P, uniformProjection]
  simp only [Fintype.sum_sum_type, B, fromRows_apply_inl, fromRows_apply_inr,
    y, Sum.elim_inl, Sum.elim_inr, rows, hf0, mul_zero, Finset.sum_const_zero,
    add_zero, ← Finset.mul_sum] at spec
  rw [div_le_div_iff₀ (by linarith : 0 < (n:ℝ)-1) (by linarith : 0 < (n:ℝ))]
  calc
    _ ≤ ((1-(n:ℝ)⁻¹)*(∑ i, f (z i)))*n := mul_le_mul_of_nonneg_right spec (by positivity)
    _ = _ := by field_simp

/-- In centroid coordinates, the deficit in the critical quadratic average is
at least one ordinary quadratic average divided by the number of critical points. -/
theorem critical_quadratic_gap {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ)
    (hz : (rootPoly z).roots.sum = 0) :
    let U := (((rootPoly z).roots.map (fun w => ‖w‖^2)).sum) / (n : ℝ)
    (((rootPoly z).derivative.roots.map (fun w => ‖w‖^2)).sum) / (n-1 : ℝ) ≤
      U - U / (n-1 : ℝ) := by
  have hdeg : (rootPoly z).natDegree = n := by simp [rootPoly]
  have h := schoenberg_centered (rootPoly z) (by simpa only [hdeg] using hn) hz
  rw [hdeg] at h
  have hnR : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  dsimp only
  rw [div_le_iff₀ (by linarith : 0 < (n:ℝ)-1)]
  refine h.trans_eq ?_
  rw [sub_mul, div_mul_cancel₀ _ (by linarith : (n:ℝ)-1 ≠ 0)]
  field_simp
  ring

end Borcea
