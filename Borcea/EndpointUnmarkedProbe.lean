import Borcea.AngularDisk
import Borcea.LargeAngularClosureDrift

namespace Borcea
open Polynomial BorceaVariance Metric

noncomputable def unmarkedPolynomial {n : ℕ} (z : Fin n → ℂ) (i : Fin n) :=
  ∏ j ∈ Finset.univ.erase i, (X-C (z j))

/-- Gaussian envelope for the product after omission of the marked occurrence.
The term linear in the test radius accounts for its missing median direction. -/
theorem EndpointViolation.unmarked_gaussian {m : ℕ} (hm : 148 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : a ≤ 1) (w : ℂ) (hw : ‖w‖ ≤ 6/25) :
    ‖(unmarkedPolynomial z i).eval w‖ ≤
      Real.exp (1-a+‖w‖+(m:ℝ)*‖w‖^2/2) := by
  let S := Finset.univ.erase i
  let t := (((m:ℝ)+1)-a)/m
  have hmp : 0 < (m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have hmR : (148:ℝ) ≤ m := by exact_mod_cast hm
  have ht : 1 ≤ t := (le_div_iff₀ hmp).mpr (by linarith)
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hsc : S.card=m := by simp [S]
  obtain ⟨u,hu,huw⟩ := exists_rotating_unit w
  let y j := u*z j
  have hune : u ≠ 0 := by intro he; simp [he] at hu
  have hy j : ‖y j‖=‖z j‖ := by simp [y,hu]
  have hd j (c : ℂ) : ‖y j-c‖ = dist (z j) (c/u) := by
    rw [show y j-c=u*(z j-c/u) by dsimp [y]; field_simp,norm_mul,hu,one_mul,dist_eq_norm]
  obtain ⟨x,hx,hproj,hxs⟩ := median_directions y (by
    intro c; simpa only [hy,hd] using v.median (c/u))
  have hs := Finset.sum_erase_add Finset.univ (fun j => ‖z j‖) (Finset.mem_univ i)
  rw [v.total,v.mark_eq,Complex.norm_real,Real.norm_of_nonneg v.radius_pos.le] at hs
  push_cast at hs
  have hxSum := Finset.sum_erase_add Finset.univ x (Finset.mem_univ i)
  rw [hxs] at hxSum
  have hraw := median_product_real_mark S y x (t:=t) (v:=-(x i)/m) ht0 (norm_nonneg w)
    ((div_le_iff₀ ht0).mpr (by linarith))
    (by rw [abs_div,abs_neg,abs_of_pos hmp,div_le_iff₀ hmp]; linarith [hx i])
    (fun j _ => hx j)
    (fun j _ => by by_cases hj : y j=0
                   · simp [hj]
                   · rw [hproj j hj,mul_comm,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hj)])
    (by simp only [hy,hsc]; dsimp only [S,t]; rw [mul_comm (m:ℝ),div_mul_cancel₀ _ hmp.ne']; linarith)
    (by rw [hsc,mul_comm (m:ℝ),div_mul_cancel₀ _ hmp.ne']; dsimp only [S]; linarith)
  have hdist (j) : dist (‖w‖:ℂ) (y j)=‖w-z j‖ := by
    rw [← huw,dist_eq_norm,show u*w-y j=u*(w-z j) by dsimp [y]; ring,norm_mul,hu,one_mul]
  have hQ : ‖(unmarkedPolynomial z i).eval w‖ = ∏ j ∈ S, ‖w-z j‖ := by
    simp [unmarkedPolynomial,S,eval_prod,norm_prod]
  simp only [hdist,← hQ,hsc] at hraw
  have hb0 : 0 ≤ t^2+‖w‖^2-2*t*‖w‖*(-x i/m) := by
    have hv : -x i/m ≤ 1 := (div_le_iff₀ hmp).mpr (by linarith [(abs_le.mp (hx i)).1])
    nlinarith only [sq_nonneg (t-‖w‖),mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2*t*‖w‖)]
  have hr := Real.log_le_sub_one_of_pos ht0
  have htn : (m:ℝ)*t=(m:ℝ)+1-a := by dsimp [t]; field_simp
  have h1 : t^2+‖w‖^2-2*t*‖w‖*(-x i/m) ≤ t^2*(1+‖w‖^2+2*‖w‖/m) := by
    have hp : t ≤ t^2 := by nlinarith [mul_nonneg ht0.le (sub_nonneg.mpr ht)]
    have htp : 1 ≤ t^2 := ht.trans hp
    rw [show 2*t*‖w‖*(-x i/m)=-(t*(2*‖w‖/m)*x i) by ring]
    nlinarith only [mul_le_mul_of_nonneg_left (abs_le.mp (hx i)).2 (by positivity : 0≤t*(2*‖w‖/m)),
      mul_le_mul_of_nonneg_right htp (sq_nonneg ‖w‖),mul_le_mul_of_nonneg_right hp (by positivity : 0≤2*‖w‖/m)]
  have h2 : t^2*(1+‖w‖^2+2*‖w‖/m) ≤ Real.exp (2*Real.log t+‖w‖^2+2*‖w‖/m) := by
    rw [show 2*Real.log t+‖w‖^2+2*‖w‖/m=Real.log (t^2)+(‖w‖^2+2*‖w‖/m) by rw [Real.log_pow]; norm_num; ring,
      Real.exp_add,Real.exp_log (sq_pos_of_pos ht0)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg t)
    linarith [Real.add_one_le_exp (‖w‖^2+2*‖w‖/m)]
  have hh := hraw.trans (pow_le_pow_left₀ hb0 (h1.trans h2) m)
  rw [← Real.exp_nat_mul] at hh
  have hx' : (m:ℝ)*(2*Real.log t+‖w‖^2+2*‖w‖/m) ≤ 2*(1-a+‖w‖+(m:ℝ)*‖w‖^2/2) := by
    have hx₁ := mul_le_mul_of_nonneg_left hr hmp.le
    have he : (m:ℝ)*(2*‖w‖/m)=2*‖w‖ := by field_simp
    linarith only [hx₁,htn,he]
  have hend := hh.trans (Real.exp_le_exp.mpr hx')
  rw [two_mul,Real.exp_add] at hend
  nlinarith only [hend,Real.exp_pos (1-a+‖w‖+(m:ℝ)*‖w‖^2/2),
    sq_nonneg (‖(unmarkedPolynomial z i).eval w‖-Real.exp (1-a+‖w‖+(m:ℝ)*‖w‖^2/2))]

end Borcea
