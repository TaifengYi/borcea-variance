import Borcea.AngularDisk
import Borcea.UniformScalar

/-! Bounds for the unmarked polynomial used by both the off-center test
and the weighted time test on the first degree-180 angular packet. -/

namespace Borcea

open Polynomial Metric Set
open scoped ComplexConjugate

noncomputable def unmarkedPolynomial {n : ℕ} (z : Fin n → ℂ) (i : Fin n) :=
  ∏ j ∈ Finset.univ.erase i, (X-C (z j))

theorem rootPoly_factor_at_mark {n : ℕ} (z : Fin n → ℂ) (i : Fin n) :
    rootPoly z = (X-C (z i))*unmarkedPolynomial z i :=
  (Finset.mul_prod_erase Finset.univ (fun j => X-C (z j)) (Finset.mem_univ i)).symm

/-- Uniform Gaussian majorant for the unmarked factor on a complex disk.
The linear term bounds the contribution of the single omitted direction. -/
theorem unmarked_gaussian_disk {n : ℕ} (hn : 149 ≤ n) (z : Fin n → ℂ) (i : Fin n)
    (hmark : ‖z i‖ ≤ 1) (hs : ∑ j, ‖z j‖ = n)
    (hm : ∀ c : ℂ, (∑ j, ‖z j‖) ≤ ∑ j, dist (z j) c) (w : ℂ) (hw : ‖w‖ ≤ 6/25) :
    ‖(unmarkedPolynomial z i).eval w‖ ≤
      Real.exp (1-‖z i‖+‖w‖+((n:ℝ)-1)*‖w‖^2/2) := by
  classical
  let S := (Finset.univ : Finset (Fin n)).erase i
  let m : ℝ := S.card
  have hmc : m=(n:ℝ)-1 := by simp [m,S,Nat.cast_sub (show 1≤n by omega)]
  have hn' : (149:ℝ) ≤ n := by exact_mod_cast hn
  have hmpos : 0<m := by linarith
  let t := ((n:ℝ)-‖z i‖)/m
  have ht : 1≤t := by dsimp [t]; rw [le_div_iff₀ hmpos]; linarith
  have htp : 0<t := by linarith
  obtain ⟨u,hu,huw⟩ := exists_rotating_unit w
  let y := fun j => u*z j
  have hune : u≠0 := by intro h; simp [h] at hu
  have hy (j) : ‖y j‖ = ‖z j‖ := by simp [y,hu]
  have hd (j) (c : ℂ) : ‖y j-c‖ = dist (z j) (c/u) := by
    rw [show y j-c=u*(z j-c/u) by dsimp [y]; field_simp,norm_mul,hu,one_mul,dist_eq_norm]
  obtain ⟨x,hx,hproj,hxsum⟩ := median_directions y (by
    intro c; simpa only [hy,hd] using hm (c/u))
  let v := -x i/m
  have hv : |v| ≤ 1/100 := by
    dsimp [v]; rw [abs_div,abs_neg,abs_of_pos hmpos,div_le_iff₀ hmpos]; linarith [hx i]
  have hxT := Finset.sum_erase_add Finset.univ x (Finset.mem_univ i)
  have hzT := Finset.sum_erase_add Finset.univ (fun j => ‖z j‖) (Finset.mem_univ i)
  have h := median_product_real_mark S y x htp (norm_nonneg w)
    (by rw [div_le_iff₀ htp]; linarith) hv (fun j _ => hx j)
    (fun j _ => by by_cases hj : y j=0
                   · simp [hj]
                   · rw [hproj j hj,mul_comm,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hj)])
    (by simp only [hy]; change (∑ j ∈ S, ‖z j‖) = m*(((n:ℝ)-‖z i‖)/m)
        rw [mul_comm m,div_mul_cancel₀ _ hmpos.ne']; dsimp [S]; linarith)
    (by change (∑ j ∈ S,x j) = m*(-x i/m)
        rw [mul_comm m,div_mul_cancel₀ _ hmpos.ne']; dsimp [S]; linarith)
  have hdist (j) : dist (‖w‖:ℂ) (y j) = ‖w-z j‖ := by
    rw [← huw,dist_eq_norm,show u*w-y j=u*(w-z j) by dsimp [y]; ring,norm_mul,hu,one_mul]
  have evalnorm : ‖(unmarkedPolynomial z i).eval w‖ = ∏ j ∈ S, ‖w-z j‖ := by
    simp [unmarkedPolynomial,S,eval_prod,norm_prod]
  simp only [hdist] at h
  have hbase : t^2+‖w‖^2-2*t*‖w‖*v ≤ t^2*(1+‖w‖^2+2*‖w‖/m) := by
    have hy₀ := mul_le_mul_of_nonneg_left (abs_le.mp (hx i)).2
      (show 0 ≤ 2*t*‖w‖/m by positivity)
    have hz₀ := mul_nonneg (sub_nonneg.mpr ht) (by positivity : 0≤t+1)
    have hz₁ := mul_nonneg (show 0 ≤ t^2-1 by nlinarith) (sq_nonneg ‖w‖)
    have hz₂ := mul_nonneg (show 0 ≤ t^2-t by nlinarith [mul_nonneg (sub_nonneg.mpr ht) htp.le])
      (show 0 ≤ 2*‖w‖/m by positivity)
    dsimp [v]; linarith only [hy₀,hz₁,hz₂]
  have hpos : 0 ≤ t^2+‖w‖^2-2*t*‖w‖*v := by
    nlinarith [sq_nonneg (t-‖w‖),mul_nonneg (mul_nonneg htp.le (norm_nonneg _))
      (show 0 ≤ 1-v by linarith [(abs_le.mp hv).2])]
  have hbt := h.trans (pow_le_pow_left₀ hpos hbase S.card)
  have hte : t ≤ Real.exp ((1-‖z i‖)/m) := by
    have htform : t = (1-‖z i‖)/m + 1 := by dsimp [t]; field_simp; linarith
    rw [htform]; exact Real.add_one_le_exp _
  have ht' := pow_le_pow_left₀ htp.le hte 2
  have hbe : 1+‖w‖^2+2*‖w‖/m ≤ Real.exp (‖w‖^2+2*‖w‖/m) :=
    (by linarith [Real.add_one_le_exp (‖w‖^2+2*‖w‖/m)])
  have hfac := mul_le_mul ht' hbe (by positivity) (sq_nonneg _)
  rw [← Real.exp_nat_mul,← Real.exp_add] at hfac
  have hend := hbt.trans (pow_le_pow_left₀ (by positivity) hfac S.card)
  rw [← Real.exp_nat_mul] at hend
  have hexp : (S.card:ℝ)*((2:ℕ)*((1-‖z i‖)/m)+(‖w‖^2+2*‖w‖/m)) =
      2*(1-‖z i‖+‖w‖+((n:ℝ)-1)*‖w‖^2/2) := by
    change m*(_+_) = _
    rw [← hmc]; field_simp; ring
  rw [hexp,two_mul,Real.exp_add,← sq,← evalnorm] at hend
  exact le_of_pow_le_pow_left₀ (by decide : 2≠0) (Real.exp_pos _).le hend

end Borcea
