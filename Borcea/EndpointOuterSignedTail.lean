import Borcea.EndpointFiniteGaussianWindow

namespace Borcea
open Set MeasureTheory BorceaVariance

theorem reciprocal_segment_deficit {m : ℕ} (q : Fin m→ℂ) (hq : ∀j,‖q j‖≤1)
    {u : ℝ} (hu : 0≤u) {δ : ℝ} (hδ : 0≤δ) (hmean : ∑j,‖1-(u:ℂ)*q j‖≤m-δ) :
    ‖∏j,(1-(u:ℂ)*q j)‖≤Real.exp (-(u^2*(∑j,‖q j‖^2)-2*u*∑j,(q j).re)/(2*(1+u))-δ) := by
  let f (j : Fin m) := ‖1-(u:ℂ)*q j‖
  have hmax j : f j≤1+u := by
    apply (norm_sub_le (1:ℂ) ((u:ℂ)*q j)).trans
    rw [norm_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg hu]
    exact add_le_add_right (mul_le_of_le_one_right hu (hq j)) _
  have sq j : (f j)^2=1-2*u*(q j).re+u^2*‖q j‖^2 := by
    dsimp only [f]
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
      Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im]
    ring
  let R := 2*(1+u)
  have hr : 0<R := by dsimp [R]; positivity
  have diff j : f j-1-(f j-1)^2/R = (1+2/R)*(f j-1)-(u^2*‖q j‖^2-2*u*(q j).re)/R := by
    apply (mul_right_cancel₀ hr.ne')
    field_simp
    linarith only [sq j]
  have hp := Finset.prod_le_prod (s:=Finset.univ) (fun j _ => norm_nonneg (1-(u:ℂ)*q j))
    (fun j _ => reciprocal_factor_penalty (show 1≤1+u by linarith) (norm_nonneg _) (hmax j))
  rw [norm_prod]
  apply hp.trans
  rw [←Real.exp_sum]
  apply Real.exp_le_exp.mpr
  change (∑j,(f j-1-(f j-1)^2/R))≤ -(u^2*(∑j,‖q j‖^2)-2*u*∑j,(q j).re)/R-δ
  simp only [diff,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_div,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  change ∑j,f j≤(m:ℝ)-δ at hmean
  have hh := mul_nonpos_of_nonneg_of_nonpos (show 0≤2/R by positivity) (show (∑j,f j)-(m:ℝ)≤0 by linarith only [hδ,hmean])
  rw [neg_div]
  nlinarith only [hh,hmean]



/-- Convexity carries the deficit in the factor sum at one quarter along the rest of the marked segment. -/
theorem reciprocal_quarter_deficit {m : ℕ} (q : Fin m→ℂ) (hq : ∀j,‖q j‖≤1)
    {a u X : ℝ} (ha : 3≤a) (hu : 1/4≤u) (hua : u≤a)
    (hx : 0≤X) (hX : X=∑j,(q j).re) (hJ : (∑j,(q j).im^2)≤8/3*X)
    (hend : ∑j,‖1-(a:ℂ)*q j‖≤m) :
    ∑j,‖1-(u:ℂ)*q j‖≤m-(X/8)*((a-u)/(a-1/4)) := by
  let f (t : ℝ) (j : Fin m) := ‖1-(t:ℂ)*q j‖
  have pt (j : Fin m) : f (1/4) j ≤ 1-(q j).re/4+(q j).im^2/24 := by
    let A := 1-(q j).re/4
    let B := (q j).im^2/24
    have hA : 3/4≤A := by dsimp [A];linarith only [(Complex.re_le_norm _).trans (hq j)]
    have hB : 0≤B := by dsimp [B]; positivity
    have e : (f (1/4) j)^2=A^2+(q j).im^2/16 := by
      dsimp only [f,A]; rw [Complex.sq_norm,Complex.normSq_apply];push_cast
      simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.one_re,Complex.one_im];norm_num;ring
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by change 0≤A+B;linarith)
    change (f (1/4) j)^2≤(A+B)^2
    have h := mul_le_mul_of_nonneg_right hA hB
    dsimp only [B] at *
    nlinarith only [h,e,sq_nonneg ((q j).im^2/24)]
  have qtr := Finset.sum_le_sum (s:=Finset.univ) fun j _ => pt j
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_div,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at qtr
  rw [←hX] at qtr
  have h4 : (∑j,f (1/4) j)≤m-X/8 := by linarith only [qtr,hJ,hx]
  let b := (a-u)/(a-1/4)
  let c := (u-1/4)/(a-1/4)
  have den : 0<a-1/4 := by linarith
  have b0 : 0≤b := div_nonneg (sub_nonneg.mpr hua) den.le
  have c0 : 0≤c := div_nonneg (sub_nonneg.mpr hu) den.le
  have bs : b+c=1 := by dsimp [b,c];rw [←add_div,div_eq_iff den.ne'];ring
  have ps : b*(1/4)+c*a=u := by dsimp [b,c];rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,div_eq_iff den.ne'];ring
  have bar j : f u j≤b*f (1/4) j+c*f a j := by
    have ib : (b:ℂ)+(c:ℂ)=1 := by exact_mod_cast bs
    have ip : (b:ℂ)*(1/4)+(c:ℂ)*a=u := by simpa only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using congrArg Complex.ofReal ps
    have e : (b:ℂ)*(1-(1/4:ℂ)*q j)+(c:ℂ)*(1-(a:ℂ)*q j)=1-(u:ℂ)*q j := by
      linear_combination ib - ip * q j
    dsimp only [f]; push_cast; rw [←e]
    exact (norm_add_le _ _).trans_eq (by rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg b0,Real.norm_of_nonneg c0])
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun j _=>bar j
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at hh
  change (∑j,f u j)≤m-X/8*b
  change (∑j,f a j)≤m at hend
  nlinarith only [hh,mul_le_mul_of_nonneg_left h4 b0,mul_le_mul_of_nonneg_left hend c0,
    congrArg (fun x : ℝ => x*(m:ℝ)) bs]

theorem reciprocal_segment_tail_signed {m : ℕ} (q : Fin m→ℂ) (hq : ∀j,‖q j‖≤1)
    {a h W X : ℝ} (hh : 1/4≤h) (ha : h≤a) (ha3 : 3≤a) (hW : W=∑j,‖q j‖^2)
    (hX : X=∑j,(q j).re) (hpos : 0≤X)
    (hJ : (∑j,(q j).im^2)≤8/3*X)
    (hend : ∑j,‖1-(a:ℂ)*q j‖≤m)
    (hd : 0<(W*h^2+2*W*h-2*X)/(2*(1+h)^2)-X/24) :
    let C := (W*h^2-2*X*h)/(2*(1+h))+X/8*(1-h/3)
    let D := (W*h^2+2*W*h-2*X)/(2*(1+h)^2)-X/24
    ‖∫u : ℝ in h..a,∏j,(1-(u:ℂ)*q j)‖≤Real.exp (-C)/D := by
  let C := (W*h^2-2*X*h)/(2*(1+h))+X/8*(1-h/3)
  let D := (W*h^2+2*W*h-2*X)/(2*(1+h)^2)-X/24
  have hWp : 0≤W := by rw [hW]; exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hD : 0<D := hd
  let g (u : ℝ) := Real.exp (-C+D*h)*Real.exp (-D*u)
  have hgc : Continuous g := by dsimp [g]; fun_prop
  have hg (u : ℝ) (hu : u∈Ioc h a) : ‖∏j,(1-(u:ℂ)*q j)‖≤g u := by
    have defic := reciprocal_quarter_deficit q hq ha3 (hh.trans hu.1.le) hu.2 hpos hX hJ hend
    have den : 0<a-1/4 := by linarith
    have non : 0≤(X/8)*((a-u)/(a-1/4)) := mul_nonneg (by linarith) (div_nonneg (sub_nonneg.mpr hu.2) den.le)
    have hb := reciprocal_segment_deficit q hq (show 0≤u by linarith only [hh,hu.1]) non defic
    have ratio : 1-u/3 ≤ (a-u)/(a-1/4) := by
      rw [le_div_iff₀ den]
      by_cases h3 : u≤3
      · nlinarith only [mul_nonneg (sub_nonneg.mpr ha3) (by linarith only [hh,hu.1] : 0≤u),h3]
      · nlinarith only [mul_nonpos_of_nonpos_of_nonneg (show 1-u/3≤0 by linarith) den.le,hu.2]
    have gain := mul_le_mul_of_nonneg_left ratio (show 0≤X/8 by linarith)
    rw [←hW,←hX] at hb
    apply hb.trans
    rw [show g u=Real.exp (-C+D*h-D*u) by dsimp [g]; rw [←Real.exp_add]; congr 1; ring,Real.exp_le_exp]
    have hhu : 0<1+h := by linarith only [hh]
    have hu0 : 0<1+u := by linarith only [hh,hu.1]
    have rem : (W*u^2-2*X*u)/(2*(1+u))+(X/8)*(1-u/3)-(C+D*(u-h)) =
        ((W+2*X)*(u-h)^2)/(2*(1+h)^2*(1+u)) := by dsimp [C,D]; field_simp; ring
    have hp : 0≤((W+2*X)*(u-h)^2)/(2*(1+h)^2*(1+u)) := by positivity
    rw [neg_div,show u^2*W-2*u*X=W*u^2-2*X*u by ring]
    nlinarith only [rem,hp,gain]
  have hi := intervalIntegral.norm_integral_le_of_norm_le (μ:=volume) ha (Filter.Eventually.of_forall hg)
    (hgc.intervalIntegrable h a)
  apply hi.trans
  rw [intervalIntegral.integral_of_le ha]
  have hgi : IntegrableOn g (Ioi h) := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hD) h).const_mul _
  apply (setIntegral_mono_set hgi (ae_restrict_of_forall_mem measurableSet_Ioi (fun u _ => show 0≤g u by dsimp [g]; positivity))
    (Filter.Eventually.of_forall (fun _ hx => hx.1))).trans
  dsimp only [g]
  rw [integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr hD),neg_div_neg_eq,←mul_div_assoc,←Real.exp_add]
  apply le_of_eq
  congr 2
  ring



end Borcea
