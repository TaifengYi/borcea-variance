import Borcea.EndpointInnerMoment

namespace Borcea
open BorceaVariance

/-- Up to degree 1221, the logarithmic critical-point mass alone excludes
a mark at distance at most a tenth from the median. -/
theorem EndpointViolation.tenth_radius_gt_through1221 {m : ℕ} (hm : 299≤m) (hm1 : m≤1220)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a) :
    1/10<a := by
  by_contra! ha
  have hcard : (rootPoly z).derivative.roots.card = m := by
    rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots,Polynomial.natDegree_derivative]
    simp [rootPoly]
  have enum := multiset_fin_enumeration (rootPoly z).derivative.roots
  rw [hcard] at enum
  obtain ⟨ζ,hζ⟩ := enum
  have hmR : 299≤(m:ℝ) := by exact_mod_cast hm
  have hmR1 : (m:ℝ)≤1220 := by exact_mod_cast hm1
  have hm0 : 0<(m:ℝ) := by positivity
  have hlog : 71/10<Real.log 1221 := by
    apply (Real.lt_log_iff_exp_lt (by norm_num)).mpr
    apply lt_of_pow_lt_pow_left₀ 10 (by positivity)
    rw [←Real.exp_nat_mul]
    have h := pow_le_pow_left₀ (Real.exp_pos 1).le (show Real.exp 1≤27183/10000 by linarith [Real.exp_one_lt_d9]) 71
    rw [←Real.exp_nat_mul] at h
    norm_num at h ⊢
    linarith
  have hh := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<1221/((m:ℝ)+1))
  rw [Real.log_div (by norm_num) (by positivity)] at hh
  have ht : 1221/((m:ℝ)+1) ≤ 1+(1220-m)/200 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hmR1) (by linarith only [hmR] : 0≤(m:ℝ)+1-200)]
  have hmass := v.inner_reciprocal_moment (by omega) (by linarith) ζ hζ
  have hs := secondMoment_reciprocal_lt_one (by omega : 0<m) a ζ (fun j => by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj))
  have h1 := Real.log_le_sub_one_of_pos (by positivity : 0<1+a^2)
  nlinarith only [hmass,hs,hh,ht,hlog,mul_le_mul_of_nonneg_left h1 hm0.le,
    mul_le_mul_of_nonneg_left hs.le hm0.le,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ v.radius_pos.le ha 2) hm0.le]

end Borcea
