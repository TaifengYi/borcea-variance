import Borcea.LowDegreeLogBounds
import Borcea.CriticalLogCell

namespace Borcea.LowDegreeCover

open BorceaVariance FiniteExclusions

/-- Jensen applied to the squared lengths of the unmarked ordinary roots.
The product identity transfers the result to the mean critical logarithm. -/
theorem Configuration.meanLog_jensen {m : ℕ} (hm : 0<m) (w : Configuration m)
    (hz : ∑ j,w.z j=0) {U ah : ℝ} (hU : (∑ j, ‖w.z j‖^2)/((m:ℝ)+1)≤U)
    (ha : w.a≤ah) (hY : 0<((m:ℝ)+1)/m*(U+ah^2)) :
    w.meanLog ≤ Real.log (((m:ℝ)+1)/m*(U+ah^2))/2-Real.log ((m:ℝ)+1)/m := by
  classical
  let S := Finset.univ.erase w.mark
  let Y := ((m:ℝ)+1)/m*(U+ah^2)
  have hm' : 0<(m:ℝ) := by exact_mod_cast hm
  have hn : 0<(m:ℝ)+1 := by positivity
  have card : S.card=m := by simp [S]
  have prod : ‖(rootPoly w.z).derivative.eval (w.z w.mark)‖ =
      ∏ j∈S, ‖(w.a:ℂ)-w.z j‖ := by rw [derivative_eval_mark,norm_prod,w.atMark]
  have pos (j) (hj : j∈S) : 0<‖(w.a:ℂ)-w.z j‖ :=
    lt_of_le_of_ne (norm_nonneg _) (Ne.symm (Finset.prod_ne_zero_iff.mp (prod ▸ norm_ne_zero_iff.mpr w.simple) j hj))
  have atom (j) (hj : j∈S) :
      2*Real.log ‖(w.a:ℂ)-w.z j‖-Real.log Y ≤ ‖(w.a:ℂ)-w.z j‖^2/Y-1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos (sq_pos_of_pos (pos j hj)) hY)
    rwa [Real.log_div (sq_pos_of_pos (pos j hj)).ne' hY.ne',Real.log_pow,Nat.cast_ofNat] at h
  have sum := Finset.sum_le_sum (s:=S) atom
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_div,Finset.sum_const,
    card,nsmul_eq_mul,mul_one] at sum
  have full := QuadraticTangZhang.centered_sum_norm_sq w.z hz (w.a:ℂ) 1
  simp only [Complex.ofReal_one,one_mul,one_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Nat.cast_add,Nat.cast_one] at full
  have erase := Finset.sum_erase_add Finset.univ (fun j => ‖(w.a:ℂ)-w.z j‖^2) (Finset.mem_univ w.mark)
  simp only [w.atMark,sub_self,norm_zero,zero_pow (by decide : (2:ℕ)≠0),add_zero] at erase
  have bound : (∑ j∈S, ‖(w.a:ℂ)-w.z j‖^2)/Y ≤ m := by
    apply (div_le_iff₀ hY).mpr
    rw [show (m:ℝ)*Y=((m:ℝ)+1)*(U+ah^2) by dsimp [Y]; field_simp]
    rw [show (∑ j∈S, ‖(w.a:ℂ)-w.z j‖^2)=_ from erase,full]
    linarith only [(div_le_iff₀ hn).mp hU,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w.nonneg ha 2) hn.le]
  have logs := physical_critical_log_sum w.z w.mark w.atMark w.critical w.enumeration (fun j => (w.far j).le)
  rw [prod, Real.log_prod (fun j hj => (pos j hj).ne')] at logs
  change (∑ j,Real.log ‖(w.a:ℂ)-w.critical j‖)/(m:ℝ) ≤ Real.log Y/2-Real.log ((m:ℝ)+1)/m
  apply (div_le_iff₀ hm').mpr
  rw [sub_mul,div_mul_cancel₀ _ hm'.ne']
  linarith only [logs,sum,bound]

end Borcea.LowDegreeCover
