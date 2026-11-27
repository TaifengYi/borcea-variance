import Borcea.EndpointOuterSignedTail

namespace Borcea
open BorceaVariance

/-- A signed lower bound for the norm deficit along a chord, retaining
both the initial real drift and the terminal deficit. -/
theorem factor_chord_signed (z : ℂ) {a t : ℝ} (ha : 0≤a) (hz : ‖z‖≤a)
    (ht : 0≤t) (ht1 : t≤1) :
    (1+a*t)*(1-‖1-(t:ℂ)*z‖) ≥ z.re*t*(1-t)+(1+a)*t^2*(1-‖1-z‖) := by
  let f := ‖1-z‖
  let p := 1-z.re
  let U := ‖1-(t:ℂ)*z‖
  let P := 1-t+t*p
  let H := 1+a*t
  let A := 1+a
  have hl : p≤f := by
    have h := Complex.re_le_norm (1-z)
    simpa only [Complex.sub_re,Complex.one_re] using h
  have fu : f≤A := (norm_sub_le (1:ℂ) z).trans (by rw [norm_one];dsimp [A];linarith only [hz])
  have pl : 1-a≤p := by dsimp [p];linarith only [(Complex.re_le_norm z).trans hz]
  have hp : 0<H := by dsimp [H];positivity
  have sq (v : ℝ) : ‖1-(v:ℂ)*z‖^2=(1-v*z.re)^2+v^2*z.im^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
      Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im]
    ring
  have ff : f^2=p^2+z.im^2 := by simpa [f,p] using sq 1
  have uu : U^2=P^2+t^2*(f^2-p^2) := by
    have h := sq t
    change U^2=_ at h
    have e : P=1-t*z.re := by dsimp [P,p];ring
    rw [e,ff];nlinarith only [h]
  have pu : p≤A := hl.trans fu
  have de : 0≤A*2*H-(1+(1+2*a)*t)*f-(1-t)*p := by
    have v₁ := mul_le_mul_of_nonneg_left fu (by positivity : 0≤1+(1+2*a)*t)
    have v₂ := mul_le_mul_of_nonneg_left pu (sub_nonneg.mpr ht1)
    dsimp only [H,A] at *
    nlinarith only [v₁,v₂]
  have non : 0≤H*P+A*t^2*(f-p) := by
    have h : 0≤1+a*t+t*p := by nlinarith only [mul_le_mul_of_nonneg_left pl ht,ht]
    have v₁ := mul_nonneg (sub_nonneg.mpr ht1) h
    have v₂ := mul_nonneg (mul_nonneg (by dsimp [A];positivity : 0≤A) (sq_nonneg t)) (norm_nonneg (1-z))
    change 0≤A*t^2*f at v₂
    dsimp [H,A,P] at *;nlinarith only [v₁,v₂]
  have id : (H*P+A*t^2*(f-p))^2-(H*U)^2 =
      t^2*(f-p)*(1-t)*(2*A*H-(1+(1+2*a)*t)*f-(1-t)*p) := by
    rw [mul_pow H U,uu];dsimp [H,A,P];ring
  have bound : H*U≤H*P+A*t^2*(f-p) := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) non
    have h := mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hl))
      (sub_nonneg.mpr ht1)) de
    nlinarith only [id,h]
  change H*(1-U)≥z.re*t*(1-t)+A*t^2*(1-f)
  dsimp only [H,P,p,A] at *;nlinarith only [bound]

/-- A whole segment of deleted-product estimates follows from the critical
factor budget at one endpoint and the signed chord inequality. -/
theorem marked_chord_factor_budget {m : ℕ} (q : Fin m→ℂ) (hq : ∀j,‖q j‖≤1)
    {a t : ℝ} (ha : 0≤a) (ht : 0≤t) (ht1 : t≤1) (endBudget : (∑j,‖1-(a:ℂ)*q j‖)≤m) :
    (1+a*t)*((m:ℝ)-∑j,‖1-((a*t:ℝ):ℂ)*q j‖) ≥ (a*t)*(1-t)*(∑j,(q j).re) := by
  have zn j : ‖(a:ℂ)*q j‖≤a := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ha]
    exact mul_le_of_le_one_right ha (hq j)
  have h j := factor_chord_signed ((a:ℂ)*q j) ha (zn j) ht ht1
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => h j)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_mul,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hsum
  have id j : (t:ℂ)*((a:ℂ)*q j)=((a*t:ℝ):ℂ)*q j := by push_cast;ring
  simp_rw [id] at hsum
  have hle := mul_nonneg (mul_nonneg (show 0≤1+a by positivity) (sq_nonneg t)) (sub_nonneg.mpr endBudget)
  linarith only [hsum,hle]

theorem marked_chord_gaussian {m : ℕ} (q : Fin m→ℂ) (hq : ∀j,‖q j‖≤1)
    {a t : ℝ} (ha : 0≤a) (ht : 0≤t) (ht1 : t≤1) (endBudget : (∑j,‖1-(a:ℂ)*q j‖)≤m)
    (drift0 : 0≤∑j,(q j).re) (moderate : 6*(∑j,(q j).re)≤a*(∑j,‖q j‖^2)) :
    let u := a*t
    ‖∏j,(1-(u:ℂ)*q j)‖≤Real.exp (-(u^2*(∑j,‖q j‖^2))/(3*(1+u))) := by
  intro u
  let W := ∑j,‖q j‖^2
  let R := ∑j,(q j).re
  let δ := u*(1-t)*R/(1+u)
  have hu : 0≤u := mul_nonneg ha ht
  have h1 : 0<1+u := by linarith only [hu]
  have hδ : 0≤δ := div_nonneg (mul_nonneg (mul_nonneg hu (sub_nonneg.mpr ht1)) drift0) h1.le
  have budget := marked_chord_factor_budget q hq ha ht ht1 endBudget
  change u*(1-t)*R≤(1+u)*((m:ℝ)-∑j,‖1-(u:ℂ)*q j‖) at budget
  have hh := (div_le_iff₀ h1).mpr (budget.trans_eq (mul_comm _ _))
  change δ≤(m:ℝ)-∑j,‖1-(u:ℂ)*q j‖ at hh
  apply (reciprocal_segment_deficit q hq hu hδ (by linarith only [hh])).trans
  apply Real.exp_le_exp.mpr
  change -(u^2*W-2*u*R)/(2*(1+u))-δ≤ -(u^2*W)/(3*(1+u))
  dsimp only [δ];field_simp
  change 6*R≤a*W at moderate
  dsimp only [u] at *
  nlinarith only [mul_le_mul_of_nonneg_right moderate (mul_nonneg ha (sq_nonneg t))]

end Borcea
