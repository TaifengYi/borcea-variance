import Borcea.EndpointOuterSignedTail
import Borcea.EndpointMidModerateMass

namespace Borcea.EndpointShape
open BorceaVariance MeasureTheory

private theorem mid_factor {x : ℝ} (hx : 0≤x) (hu : x≤7/2) :
    x≤Real.exp (x-1-(x-1)^2/7) := by
  simpa only [show 2*(7/2:ℝ)=7 by norm_num] using reciprocal_factor_penalty (by norm_num : (1:ℝ)≤7/2) hx hu
theorem mid_deleted_decay {m : ℕ} (q : Fin m → ℂ) (hq : ∀ j, ‖q j‖≤1)
    {u : ℝ} (hu : 0≤u) (hu6 : u≤9/4) (hmean : ∑ j, ‖1-(u:ℂ)*q j‖ ≤ m) :
    directMajorant q u 1 ≤ (∑ j,‖q j‖^2)*4*
      Real.exp (-(u^2*(∑ j,‖q j‖^2)-2*u*∑j,(q j).re)/7) := by
  let f (j : Fin m) := ‖1-(u:ℂ)*q j‖
  let F (j : Fin m) := f j-1-(f j-1)^2/7
  let E := -(u^2*(∑ j,‖q j‖^2)-2*u*∑j,(q j).re)/7
  have hmax j : f j ≤ 7/2 := by
    apply (norm_sub_le (1:ℂ) ((u:ℂ)*q j)).trans
    rw [norm_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg hu]
    linarith [mul_le_of_le_one_right hu (hq j)]
  have sq j : (f j)^2=1-2*u*(q j).re+u^2*‖q j‖^2 := by
    dsimp only [f]
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
      Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im]
    ring
  have diff (j : Fin m) : F j =
      (9/7)*(f j-1) - (u^2*‖q j‖^2-2*u*(q j).re)/7 := by dsimp only [F]; linarith only [sq j]
  have hsum : ∑ j,F j ≤ E := by
    simp only [diff,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_div,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    change ∑ j,f j ≤ (m:ℝ) at hmean
    dsimp only [E]; linarith only [hmean]
  have hexp : Real.exp (8/7:ℝ) ≤ 4 := by
    apply le_of_pow_le_pow_left₀ (by decide : (7:ℕ)≠0) (by norm_num)
    rw [←Real.exp_nat_mul]
    have z := pow_le_pow_left₀ (Real.exp_nonneg 1) Real.exp_one_lt_three.le 8
    rw [←Real.exp_nat_mul] at z
    norm_num at z ⊢
    linarith only [z]
  have hdel (j : Fin m) : (∏ k ∈ Finset.univ.erase j, f k) ≤ 4*Real.exp E := by
    have hlo : -(8/7:ℝ) ≤ F j := by
      have h0 : 0≤f j := norm_nonneg _
      dsimp only [F]; nlinarith only [mul_nonneg h0 (sub_nonneg.mpr (hmax j)),h0]
    have hs := Finset.sum_erase_add Finset.univ F (Finset.mem_univ j)
    have h := Finset.prod_le_prod (s:=Finset.univ.erase j) (fun k _ => (norm_nonneg _ : 0≤f k))
      (fun k _ => (mid_factor (norm_nonneg _) (hmax k) : f k≤Real.exp (F k)))
    rw [←Real.exp_sum] at h
    apply h.trans
    calc
      _ ≤ Real.exp (8/7+E) := Real.exp_le_exp.mpr (by linarith only [hs,hsum,hlo])
      _ ≤ _ := by rw [Real.exp_add]; exact mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
  unfold directMajorant
  simp only [Complex.ofReal_one,mul_one]
  rw [mul_assoc,Finset.sum_mul]
  exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hdel j) (sq_nonneg _))


theorem mid_moderate_terminal {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 3/2≤a) (hA : a≤9/4)
    (low : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ))
    {t : ℝ} (ht : 9/10≤t) (hT : t≤1) :
    let q := reciprocalFamily a ζ
    directMajorant q a t≤(∑j,‖q j‖^2)*(4*Real.exp (-(m:ℝ)/25)) := by
  intro q
  let s := secondMoment q
  let k := a*s
  let μ := (mean q).re
  have ap := v.radius_pos
  have tn : 0≤t := by linarith
  have mp : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  obtain ⟨kmin,_,_⟩ := moderate_annulus_mass (by omega : 0<m) v ζ hζ ha hA low
  change 3/8≤k at kmin
  change 6*μ≤k at low
  have far j : 1<‖(a:ℂ)-ζ j‖ := by
    have mem : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots mem)
  have qn j : ‖q j‖≤1 := (norm_inv _).trans_le (inv_le_one_of_one_le₀ (far j).le)
  have ub : a*t≤a := mul_le_of_le_one_right ap.le hT
  have H := mid_deleted_decay q qn (mul_nonneg ap.le tn) (ub.trans hA)
    (v.segment_factor_budget (by omega) ζ hζ (mul_nonneg ap.le tn) ub)
  have ID : directMajorant q (a*t) 1=directMajorant q a t := by
    simp [directMajorant,Complex.ofReal_mul,mul_assoc]
  rw [ID,mul_assoc] at H
  apply H.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    (Finset.sum_nonneg fun _ _=>sq_nonneg _))
  have sum : (∑j,(q j).re)=(m:ℝ)*μ := by change _=(m:ℝ)*((∑j,(q j).re)/(m:ℝ));field_simp
  rw [sum,sum_sq_eq_card_mul_secondMoment (by omega : 0<m)]
  have w : 17/30≤t-1/3 := by linarith only [ht]
  have at0 := mul_le_mul ha ht (by norm_num : (0:ℝ)≤9/10) ap.le
  have kw := mul_le_mul kmin w (by norm_num : (0:ℝ)≤17/30) (by linarith only [kmin] : 0≤k)
  have H1 := mul_le_mul at0 kw (by norm_num : (0:ℝ)≤3/8*(17/30)) (mul_nonneg ap.le tn)
  have H2 := mul_le_mul_of_nonneg_left low (mul_nonneg ap.le tn)
  have rate : (7/25:ℝ)≤(a*t)^2*s-2*(a*t)*μ := by dsimp only [k] at H1 H2; nlinarith only [H1,H2]
  nlinarith only [mul_le_mul_of_nonneg_left rate mp.le]

#print axioms mid_moderate_terminal
end Borcea.EndpointShape
