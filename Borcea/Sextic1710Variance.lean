import Borcea.ConditionalCap

namespace Borcea
open scoped ComplexConjugate

private theorem dual_moment {n : ℕ} (hnat : 0 < n) {p q : ℝ} (hpq : p.HolderConjugate q) (z : Fin n → ℂ)
    (hz : ∑ j, z j = 0) (hv : variance p z < 1) :
    ((∑ j, ‖z j‖ ^ 2) / (n : ℝ)) ^ q ≤
      (∑ j, ‖z j‖ ^ q) / n := by
  let U := (∑ j, ‖z j‖ ^ 2) / (n : ℝ)
  have hU0 : 0 ≤ U := by dsimp [U]; positivity
  have hn : 0 < (n : ℝ) := by exact_mod_cast hnat
  have hpair := holder_centered_pairing hnat hpq z (fun j => conj (z j))
    (by rw [← map_sum, hz, map_zero]) hv
  have hnorm : ‖∑ j, conj (z j) * z j‖ = ∑ j, ‖z j‖ ^ 2 := by
    simp only [← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_sum,
      Complex.norm_real, Real.norm_eq_abs, Complex.normSq_eq_norm_sq]
    exact abs_of_nonneg (by positivity)
  rw [hnorm] at hpair
  simp only [Complex.norm_conj] at hpair
  exact
    (Real.le_rpow_inv_iff_of_pos hU0 (by positivity) hpq.symm.pos).1
      ((div_le_iff₀ hn).2 (by simpa only [one_div, mul_comm (n : ℝ)] using hpair))

/-- Mark-conditioned quadratic variance bound at exponent 17/10. -/
theorem conditional_variance_cap_1710 {n : ℕ} (hn : 4 ≤ n) (z : Fin n → ℂ) (i : Fin n)
    (hz : (∑ j, z j) = 0) (hv : variance (17/10) z < 1) :
    let U := (∑ j, ‖z j‖^2)/(n:ℝ)
    let m := (n:ℝ)-1
    let u := ‖z i‖/Real.sqrt U
    let b := -u/m
    let S := Real.sqrt ((m+1)*(m-u^2))/m
    1 ≤ U → ∃ w : ℝ, |w| ≤ 1/Real.sqrt (m-1) ∧
      let A := (m-2)*w/2
      let H := Real.sqrt (m/2-m*(m-2)*w^2/4)
      U ≤ ((u^(17/7:ℝ)+|b+S*(-A-H)|^(17/7:ℝ)+(m-2)*|b+S*w|^(17/7:ℝ)+
        |b+S*(-A+H)|^(17/7:ℝ))/(n:ℝ))^(14/17:ℝ) := by
  intro U m u b S hU
  let R := Real.sqrt U
  let v (j : Fin n) := z j / (R : ℂ)
  let q := (17/7 : ℝ)
  have hUpos : 0 < U := by linarith
  have hR : 0 < R := Real.sqrt_pos.mpr hUpos
  have hnR : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hR2 : R^2 = U := Real.sq_sqrt hUpos.le
  have hnorm (j : Fin n) : ‖v j‖ = ‖z j‖/R := by
    simp [v,Real.norm_of_nonneg hR.le]
  have hcen : (∑ j, v j) = 0 := by simp [v, ← Finset.sum_div,hz]
  have hquad : ∑ j, ‖v j‖^2 = n := by
    simp only [hnorm,div_pow,← Finset.sum_div,hR2]
    apply (div_eq_iff hUpos.ne').mpr
    dsimp [U]; field_simp
  have hdiv (j : Fin n) : ‖v j‖^q = ‖z j‖^q/R^q := by
    rw [hnorm,Real.div_rpow (norm_nonneg _) hR.le]
  have hbase := dual_moment (by omega) (p:=17/10) (q:=17/7) (Real.holderConjugate_iff.mpr (by norm_num)) z hz hv
  change U^q ≤ _ at hbase
  have hRq : 0 < R^q := Real.rpow_pos_of_pos hR _
  have hpow : (R^q)^2 = U^q := by
    rw [← hR2, sq R, Real.mul_rpow hR.le hR.le, sq]
  have hdual : R^q ≤ (∑ j, ‖v j‖^q)/(n:ℝ) := by
    simp only [hdiv, ← Finset.sum_div]
    rw [div_div, mul_comm (R^q), ← div_div, le_div_iff₀ hRq, ← sq, hpow]
    exact hbase
  have hq : 2 < q := by norm_num [q]
  obtain ⟨w,hw,hcap⟩ := conditional_moment_cap hn v i hcen hquad hq
  refine ⟨w,hw,?_⟩
  dsimp only at hcap ⊢
  simp only [hnorm] at hcap
  simp only [hnorm] at hdual
  have ht := Real.rpow_le_rpow hRq.le
    (hdual.trans (div_le_div_of_nonneg_right hcap hnR.le)) (by norm_num : (0:ℝ) ≤ 14/17)
  rw [← Real.rpow_mul hR.le, show q*(14/17)=(2:ℕ) by norm_num [q], Real.rpow_natCast,hR2] at ht
  exact ht

/-- Appending a zero coordinate to a normalized vector converts the conditional
moment theorem to the one-parameter unconditional moment theorem. -/
theorem unmarked_moment_scan {n : ℕ} (hn : 3≤n) (x : Fin n → ℂ) (hx : ∑ j,x j=0)
    (hquad : ∑ j, ‖x j‖^2=n) {q : ℝ} (hq : 2<q) :
    ∃ w : ℝ, |w|≤1/Real.sqrt ((n:ℝ)-1) ∧
      let A := ((n:ℝ)-2)*w/2
      let H := Real.sqrt ((n:ℝ)/2-(n:ℝ)*((n:ℝ)-2)*w^2/4)
      ∑ j, ‖x j‖^q ≤ |(-A-H)|^q+((n:ℝ)-2)*|w|^q+|-A+H|^q := by
  let N := (n:ℝ)
  let S := Real.sqrt ((N+1)*N)/N
  have hp : 0<N := by dsimp only [N]; exact_mod_cast (show 0<n by omega)
  have hs : 0<S := Real.sqrt_pos.mpr (mul_pos (by linarith) hp) |> fun h => div_pos h hp
  have hs2 : S^2*N=N+1 := by dsimp only [S]; rw [div_pow,Real.sq_sqrt (by positivity)]; field_simp
  let y : Fin (n+1) → ℂ := Fin.cons 0 (fun j => (S:ℂ)*x j)
  have hy : ∑j,y j=0 := by simp [y,Fin.sum_univ_succ,← Finset.mul_sum,hx]
  have hy2 : ∑j,‖y j‖^2 = (n+1:ℕ) := by
    simpa [y,Fin.sum_univ_succ,norm_mul,Real.norm_of_nonneg hs.le,mul_pow,← Finset.mul_sum,hquad,N] using hs2
  obtain ⟨w,hw,hm⟩ := conditional_moment_cap (show 4≤n+1 by omega) y 0 hy hy2 hq
  simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,y,Fin.cons_zero,norm_zero,neg_zero,
    zero_div,zero_add] at hw hm
  refine ⟨w,hw,?_⟩
  have hq0 : 0<q := by linarith
  simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,norm_zero,Real.zero_rpow hq0.ne',zero_add,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.le,Real.mul_rpow hs.le (norm_nonneg _),← Finset.mul_sum] at hm
  let A := ((n:ℝ)-2)*w/2
  let H := Real.sqrt ((n:ℝ)/2-(n:ℝ)*((n:ℝ)-2)*w^2/4)
  change S^q*(∑j, ‖x j‖^q) ≤ _ at hm
  rw [show (0:ℝ)^2=0 by norm_num,sub_zero] at hm
  change _ ≤ |S*(-A-H)|^q+((n:ℝ)-2)*|S*w|^q+|S*(-A+H)|^q at hm
  simp only [abs_mul,abs_of_nonneg hs.le,Real.mul_rpow hs.le (abs_nonneg _)] at hm
  change ∑j, ‖x j‖^q ≤ |-A-H|^q+((n:ℝ)-2)*|w|^q+|-A+H|^q
  apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hs q)).mp
  linarith only [hm]

/-- It suffices to bound the single real moment parameter in order to certify
the ordinary quadratic cap at the fixed exponent. -/
theorem ordinary_variance_of_scan {n : ℕ} (hn : 3≤n) (z : Fin n → ℂ) (hz : ∑j,z j=0)
    (hv : variance (17/10) z < 1) {cap : ℝ} (hcap : 1≤cap)
    (scan : ∀ w : ℝ, |w|≤1/Real.sqrt ((n:ℝ)-1) →
      let A := ((n:ℝ)-2)*w/2
      let H := Real.sqrt ((n:ℝ)/2-(n:ℝ)*((n:ℝ)-2)*w^2/4)
      |(-A-H)|^(17/7:ℝ)+((n:ℝ)-2)*|w|^(17/7:ℝ)+|-A+H|^(17/7:ℝ) ≤ (n:ℝ)*cap^(17/14:ℝ)) :
    (∑ j, ‖z j‖^2)/(n:ℝ) ≤ cap := by
  let U := (∑ j, ‖z j‖^2)/(n:ℝ)
  by_cases hU : U ≤ 1
  · exact hU.trans hcap
  let R := Real.sqrt U
  have hp : 0<U := by linarith
  have hR : 0<R := Real.sqrt_pos.mpr hp
  have hR2 : R^2=U := Real.sq_sqrt hp.le
  have hnR : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  let x (j : Fin n) := z j/(R:ℂ)
  have hnorm (j : Fin n) : ‖x j‖=‖z j‖/R := by simp [x,Real.norm_of_nonneg hR.le]
  have hx : (∑j,x j)=0 := by simp [x,← Finset.sum_div,hz]
  have hx2 : ∑j,‖x j‖^2=n := by
    simp only [hnorm,div_pow,← Finset.sum_div,hR2]
    apply (div_eq_iff hp.ne').mpr
    dsimp only [U]; field_simp
  obtain ⟨w,hw,hs⟩ := unmarked_moment_scan hn x hx hx2 (by norm_num : 2<(17/7:ℝ))
  have hbound := hs.trans (scan w hw)
  have hdual := dual_moment (by omega) (p:=17/10) (q:=17/7) (Real.holderConjugate_iff.mpr (by norm_num)) z hz hv
  change U^(17/7:ℝ) ≤ _ at hdual
  simp only [hnorm,Real.div_rpow (norm_nonneg _) hR.le,← Finset.sum_div] at hbound
  have hcost := (div_le_iff₀ (Real.rpow_pos_of_pos hR (17/7:ℝ))).mp hbound
  have hdual' := (le_div_iff₀ hnR).mp hdual
  have hRp : R^(17/7:ℝ) = U^(17/14:ℝ) := by
    dsimp only [R]; rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp.le]; norm_num
  have hpow : U^(17/7:ℝ)=U^(17/14:ℝ)*U^(17/14:ℝ) := by rw [← Real.rpow_add hp]; norm_num
  rw [hRp] at hcost
  rw [hpow] at hdual'
  have hh := hdual'.trans hcost
  rw [show U^(17/14:ℝ)*U^(17/14:ℝ)*(n:ℝ) = (n:ℝ)*U^(17/14:ℝ)*U^(17/14:ℝ) by ring] at hh
  have bound := (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hp (17/14:ℝ))).mp hh
  exact (Real.rpow_le_rpow_iff hp.le (by linarith : 0≤cap) (by norm_num : 0<(17/14:ℝ))).mp
    ((mul_le_mul_iff_right₀ hnR).mp bound)
end Borcea
