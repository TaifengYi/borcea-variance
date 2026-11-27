import Borcea.EndpointSignedCubic
import Borcea.LargeAngularClosureTrace

namespace Borcea
open BorceaVariance

/-- The angular denominator controlled by the signed third moment.
Here J is the sum of squared imaginary parts and T is an upper
bound for the angularly weighted negative real part. -/
theorem endpoint_signed_angular_denominator_of_slack {m : ℕ} (q : Fin m → ℂ) (hq : ∀j, ‖q j‖≤1)
    {a J R T δ : ℝ} (ha : 0<a) (hJ : 0<J)
    (hEnd : ∑j,‖1-(a:ℂ)*q j‖≤(m:ℝ)-a*δ) (hY : ∑j,(q j).im^2=J)
    (hR : ∑j,(q j).re=R) (hT : -(∑j,(q j).re*(q j).im^2)≤J*T) :
    a*J ≤ (R-δ)*(1+a*T+Real.sqrt (1+2*a*T+a^2)) := by
  let F (j : Fin m) := ‖1-(a:ℂ)*q j‖
  let E (j : Fin m) := 1-a*(q j).re
  let H (j : Fin m) := F j-E j
  let G (j : Fin m) := F j+E j
  let Z := 1+2*a*T+a^2
  have hf (j) : 0≤F j := norm_nonneg _
  have he (j) : |E j|≤F j := by simpa only [E,F,Complex.sub_re,Complex.one_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using Complex.abs_re_le_norm (1-(a:ℂ)*q j)
  have hh0 (j) : 0≤H j := sub_nonneg.mpr ((le_abs_self _).trans (he j))
  have hg0 (j) : 0≤G j := by dsimp [G]; linarith only [(neg_le_abs (E j)).trans (he j)]
  have hw (j) : (F j)^2 = 1-2*a*(q j).re+a^2*‖q j‖^2 := by
    dsimp only [F]; rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
    simp [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im]; ring
  have hfac (j) : H j*G j=(a*(q j).im)^2 := by
    have hsq := hw j
    have hn : ‖q j‖^2=(q j).re^2+(q j).im^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; ring
    rw [hn] at hsq
    dsimp only [H,G,E]; nlinarith only [hsq]
  have hHS : ∑j,H j ≤ a*(R-δ) := by
    simp only [H,E,Finset.sum_sub_distrib,←Finset.mul_sum,hR,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    change ∑j,F j≤(m:ℝ)-a*δ at hEnd; nlinarith only [hEnd]
  have hRn : 0≤R-δ := (mul_nonneg_iff_of_pos_left ha).mp ((Finset.sum_nonneg (fun j _ => hh0 j)).trans hHS)
  have hFs (j) : (q j).im^2*(F j)^2≤(1+a^2)*(q j).im^2-(2*a)*((q j).re*(q j).im^2) := by
    rw [hw]
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hq j) 2
    nlinarith only [mul_le_mul_of_nonneg_left h2 (mul_nonneg (sq_nonneg a) (sq_nonneg (q j).im))]
  have hFs' := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hFs j)
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum,hY] at hFs'
  have hWs : (∑j,(q j).im^2*(F j)^2)≤J*Z := by
    dsimp only [Z]
    nlinarith only [hFs',mul_le_mul_of_nonneg_left hT ha.le]
  have hZ : 0≤Z := (mul_nonneg_iff_of_pos_left hJ).mp
    ((Finset.sum_nonneg (fun j _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans hWs)
  have hWF : ∑j,(q j).im^2*F j ≤ J*Real.sqrt Z := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => |(q j).im|)
      (fun j => |(q j).im| *F j)
    have pp (j) : |(q j).im| *(|(q j).im| *F j)=(q j).im^2*F j := by rw [←mul_assoc,←sq,sq_abs]
    simp only [pp,mul_pow,sq_abs,hY] at hcs
    apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (by positivity)
    rw [mul_pow,Real.sq_sqrt hZ]
    nlinarith only [hcs,mul_le_mul_of_nonneg_left hWs hJ.le]
  have hWG : (∑j,(q j).im^2*G j)≤J*(1+a*T+Real.sqrt Z) := by
    have eq (j) : (q j).im^2*G j=(q j).im^2*F j+(q j).im^2-a*((q j).re*(q j).im^2) := by dsimp only [G,E]; ring
    simp only [eq,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,hY]
    nlinarith only [hWF,mul_le_mul_of_nonneg_left hT ha.le]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => Real.sqrt (H j))
    (fun j => |(q j).im| *Real.sqrt (G j))
  have pp (j) : Real.sqrt (H j)*(|(q j).im| *Real.sqrt (G j))=a*(q j).im^2 := by
    rw [mul_left_comm,←Real.sqrt_mul (hh0 j),hfac,Real.sqrt_sq_eq_abs,abs_mul,abs_of_nonneg ha.le]
    rw [mul_left_comm,←sq,sq_abs]
  simp only [pp,mul_pow,sq_abs,Real.sq_sqrt (hh0 _),Real.sq_sqrt (hg0 _),←Finset.mul_sum,hY] at hcs
  have hm := mul_le_mul hHS hWG (Finset.sum_nonneg (fun j _ => mul_nonneg (sq_nonneg _) (hg0 j))) (mul_nonneg ha.le hRn)
  apply (mul_le_mul_iff_right₀ (mul_pos ha hJ)).mp
  change _ ≤ a*J*((R-δ)*(1+a*T+Real.sqrt Z))
  nlinarith only [hcs,hm]

theorem endpoint_signed_angular_denominator {m : ℕ} (q : Fin m → ℂ) (hq : ∀j, ‖q j‖≤1)
    {a J R T : ℝ} (ha : 0<a) (hJ : 0<J)
    (hEnd : ∑j,‖1-(a:ℂ)*q j‖≤m) (hY : ∑j,(q j).im^2=J)
    (hR : ∑j,(q j).re=R) (hT : -(∑j,(q j).re*(q j).im^2)≤J*T) :
    a*J ≤ R*(1+a*T+Real.sqrt (1+2*a*T+a^2)) := by
  simpa only [sub_zero] using endpoint_signed_angular_denominator_of_slack q hq ha hJ (δ:=0)
    (by simpa using hEnd) hY hR hT

/-- The physical drift lower bound, including the critical trace gap
and the logarithm of the marked derivative product. All denominators
in the normalized moment variables have been cleared. -/
theorem EndpointViolation.signed_angular_trace_lower_bound {m : ℕ} (hm : 0<m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha1 : a≤1) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {W U ρ T : ℝ} (hJU : 0<W*U) (hY : ∑j,(reciprocalFamily a ζ j).im^2=W*U)
    (hR : ∑j,(reciprocalFamily a ζ j).re=a*W*ρ)
    (hT : -(∑j,(reciprocalFamily a ζ j).re*(reciprocalFamily a ζ j).im^2)≤(W*U)*T) :
    let D := ‖(rootPoly z).derivative.eval (z i)‖/((m:ℝ)+1)
    let S := (m:ℝ)-(∑j,‖ζ j‖)+(1-a)*Real.log D
    let Y := a^2*W
    Y*U≤(Y*ρ-S)*(1+a*T+Real.sqrt (1+2*a*T+a^2)) := by
  let q := reciprocalFamily a ζ
  let D := ‖(rootPoly z).derivative.eval (z i)‖/((m:ℝ)+1)
  let S := (m:ℝ)-(∑j,‖ζ j‖)+(1-a)*Real.log D
  let K := 1+a*T+Real.sqrt (1+2*a*T+a^2)
  have hp := v.radius_pos
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hq j : ‖q j‖≤1 := by
    have hj : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ]; simp
    have h := v.outside _ (Polynomial.isRoot_of_mem_roots hj)
    rw [v.mark_eq,dist_eq_norm] at h
    change ‖((a:ℂ)-ζ j)⁻¹‖≤1; rw [norm_inv]; exact inv_le_one_of_one_le₀ h.le
  obtain ⟨_,htrace,_⟩ := v.small_signed_trace hm ha1 ζ hζ
  change S≤(m:ℝ)*(1-factorMean q a 1) at htrace
  have he : (m:ℝ)*factorMean q a 1=∑j,‖1-(a:ℂ)*q j‖ := by
    simp [factorMean,mul_div_cancel₀ _ hmR.ne']
  have hs : a*(S/a)=S := mul_div_cancel₀ _ hp.ne'
  have hf : ∑j,‖1-(a:ℂ)*q j‖ ≤ (m:ℝ)-a*(S/a) := by nlinarith only [htrace,he,hs]
  have h := endpoint_signed_angular_denominator_of_slack q hq hp hJU hf hY hR hT
  change a*(W*U)≤(a*W*ρ-S/a)*K at h
  change (a^2*W)*U≤((a^2*W)*ρ-S)*K
  nlinarith only [mul_le_mul_of_nonneg_left h hp.le,congrArg (fun x : ℝ => x*K) hs]

end Borcea
