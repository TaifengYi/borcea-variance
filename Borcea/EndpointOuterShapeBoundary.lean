import Borcea.EndpointOuterShapeDrift300
import Borcea.EndpointMiddleAdjointPrice

namespace Borcea.EndpointShape
open BorceaVariance MeasureTheory

theorem degree_decay {M m : ℕ} (hM : 299≤M) (hm : M≤m) {E : ℝ}
    (check : (M:ℝ)*Real.exp (-(M:ℝ)/32)≤E) : (m:ℝ)*Real.exp (-(m:ℝ)/32)≤E := by
  induction m, hm using Nat.le_induction with
  | base => exact check
  | succ m hm ih =>
    have hR : 299≤(m:ℝ) := by exact_mod_cast (hM.trans hm)
    have E0 := (mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (Real.exp_nonneg _)).trans ih
    push_cast
    rw [show -((m:ℝ)+1)/32= -(m:ℝ)/32+ -(1/32) by ring,Real.exp_add,Real.exp_neg,
      ←mul_assoc,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    have a := mul_le_mul_of_nonneg_right (show (m:ℝ)+1≤(1+1/32)*(m:ℝ) by linarith only [hR])
      (Real.exp_nonneg (-(m:ℝ)/32))
    have u := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1/32:ℝ)) E0
    nlinarith only [a,ih,u,mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ)≤1/32)]

theorem late_budget {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 9/4≤a) (hA : a≤6) {E : ℝ} (hd : (m:ℝ)*Real.exp (-(m:ℝ)/32)≤E)
    (p : ℕ) {cap : ℝ} (hcap : a^(p+1)*secondMoment (reciprocalFamily a ζ)≤cap) :
    a^(p+1)*(∫t in (1/4:ℝ)..1,t^p*directMajorant (reciprocalFamily a ζ) a t)≤
      cap*E*(((1/2:ℝ)^(p+1)-(1/4:ℝ)^(p+1))/(p+1)+
        (1-(1/2:ℝ)^(p+1))/(p+1)/1000) := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let F (t:ℝ) := a^(p+1)*(t^p*directMajorant q a t)
  have hp := v.radius_pos
  have hm0 : 0<m := by omega
  have hR : (299:ℝ)≤m := by exact_mod_cast hm
  have cap0 : 0≤cap := (mul_nonneg (pow_nonneg hp.le _) (QuadraticTangZhang.secondMoment_nonneg _)).trans hcap
  have S : ∑j,‖q j‖^2=(m:ℝ)*s := sum_sq_eq_card_mul_secondMoment hm0 _
  have de0 : Real.exp (-(m:ℝ)/32)≤1/1000 := by
    rw [show -(m:ℝ)/32= -((m:ℝ)/32) by ring,Real.exp_neg,←one_div]
    have e := exp_lower_quadratic_after_nat (x:=(7:ℝ)) 7 (by norm_num)
    norm_num at e
    exact one_div_le_one_div_of_le (by norm_num) ((by linarith only [e] : (1000:ℝ)≤Real.exp 7).trans
      (Real.exp_le_exp.mpr (by linarith only [hR])))
  have de2 : (m:ℝ)*Real.exp (-(m:ℝ)/16)≤E/1000 := by
    have H := mul_le_mul hd de0 (Real.exp_nonneg _) ((mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _)).trans hd)
    rw [mul_assoc,←Real.exp_add,show -(m:ℝ)/32 + -(m:ℝ)/32 = -(m:ℝ)/16 by ring] at H
    linarith only [H]
  have bound (t d b : ℝ) (tt : 0≤t) (dec : (m:ℝ)*Real.exp d≤b)
      (H : directMajorant q a t≤(∑j,‖q j‖^2)*Real.exp d) : F t≤t^p*(cap*b) := by
    rw [S] at H
    have H1 := mul_le_mul_of_nonneg_left H (mul_nonneg (pow_nonneg hp.le (p+1)) (pow_nonneg tt p))
    have H2 := mul_le_mul hcap dec (mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _)) cap0
    change a^(p+1)*s≤cap at hcap
    dsimp only [F]
    change a^(p+1)*s*((m:ℝ)*Real.exp d)≤_ at H2
    nlinarith only [H1,mul_le_mul_of_nonneg_left H2 (pow_nonneg tt p)]
  have cont : Continuous F := by dsimp only [F];unfold directMajorant;fun_prop
  have mI := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (1/4:ℝ)≤1/2)
    (cont.intervalIntegrable _ _) (((continuous_id.pow p).mul_const (cap*E)).intervalIntegrable _ _)
    (fun t ht=>bound t _ E (by linarith only [ht.1]) hd
      (terminal_three_quarters_from300 hm v ζ hζ ha hA ht.1 (by linarith only [ht.2])).2)
  have lI := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (1/2:ℝ)≤1)
    (cont.intervalIntegrable _ _) (((continuous_id.pow p).mul_const (cap*(E/1000))).intervalIntegrable _ _)
    (fun t ht=>bound t _ _ (by linarith only [ht.1]) de2
      (terminal_half_from300 hm v ζ hζ ha hA ht.1 ht.2).2)
  simp only [Pi.pow_apply,id_eq,intervalIntegral.integral_mul_const,integral_pow,one_pow] at mI lI
  rw [←intervalIntegral.integral_const_mul]
  change (∫t in (1/4:ℝ)..1,F t)≤_
  rw [←intervalIntegral.integral_add_adjacent_intervals (cont.intervalIntegrable (μ:=volume) (1/4) (1/2))
    (cont.intervalIntegrable _ 1)]
  apply (add_le_add mI lI).trans_eq
  ring

/-- At outer marks the reciprocal determinant makes the adjoint's value at
both ends negligible. -/
theorem outer_adjoint_floor {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 9/4≤a) (hA : a≤6) (hμ : 0<(mean (reciprocalFamily a ζ)).re)
    (hJ : let q := reciprocalFamily a ζ
      (∑j,(q j).im^2)≤23/100*(∑j,‖q j‖^2)) :
    84/100≤23/5*a^3*(∫t in (0:ℝ)..1,t^2*directMajorant (reciprocalFamily a ζ) a t) := by
  let q := reciprocalFamily a ζ
  let W := ∑j,‖q j‖^2
  let M := ∑j,(a:ℂ)*q j
  let Q := ∑j,((a:ℂ)*q j)^2
  let J := jointProduct (fun j=>z (i.succAbove j)) q
  have hp := v.radius_pos
  have hm0 : 0<m := by omega
  have mp : 0<(m:ℝ) := by exact_mod_cast hm0
  have mr : (299:ℝ)≤m := by exact_mod_cast hm
  obtain ⟨hwm,mass,mr0,_,Qeq,Qnorm,_⟩ := v.gaussian_reciprocal_moments hm0 ζ hζ
  change W≤(m:ℝ) at hwm
  change (m:ℝ)≤(1+a)^2*W at mass
  have wp : 0<W := by by_contra! h;nlinarith only [mass,mp,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (1+a)) h]
  have Me : M=(a:ℂ)*∑j,q j := by dsimp only [M];rw [Finset.mul_sum]
  have Qe : Q=((a^2:ℝ):ℂ)*∑j,q j^2 := by dsimp only [Q];push_cast;simp [mul_pow,Finset.mul_sum]
  have Mp : 0≤M.re := by
    rw [Me,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_nonneg hp.le mr0
  have Qr : 54/100*(a^2*W)≤Q.re := by
    rw [Qe,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Qeq]
    change (∑j,(q j).im^2)≤23/100*W at hJ
    nlinarith only [mul_le_mul_of_nonneg_left hJ (sq_nonneg a)]
  have Qn : ‖Q‖≤a^2*W := by
    rw [Qe,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left Qnorm (sq_nonneg _)
  have price := v.marked_gaussian_adjoint_price ζ hζ (W:=a^2*W) (by positivity) Mp Qr Qn
  change _≤23/5*‖originProduct q a 1‖+(Real.sqrt (a^2*W)+‖M‖)*‖J‖/((m:ℝ)+1)+_ at price
  have far j : 1<‖(a:ℂ)-ζ j‖ := by
    have mem : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots mem)
  have qn j : ‖q j‖≤1 := (norm_inv _).trans_le (inv_le_one_of_one_le₀ (far j).le)
  have he : factorMean q a 1≤1 := by
    simpa only [factorMean,Complex.ofReal_one,mul_one,div_le_one mp,q] using
      v.segment_factor_budget hm0 ζ hζ hp.le le_rfl
  have as2 := FiniteExclusions.scaled_secondMoment_le_one_add_factor hm0 a hp.le ζ (fun j=>(far j).le) he
  change a*secondMoment q≤1+1 at as2
  have s0 := QuadraticTangZhang.secondMoment_nonneg q
  have s9 : Real.sqrt (secondMoment q)≤19/20 := (Real.sqrt_le_left (by norm_num)).mpr (by
    nlinarith only [as2,mul_le_mul_of_nonneg_right ha s0])
  have gain : (Real.sqrt (secondMoment q))^m≤1/10000 :=
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) s9 m).trans
      ((pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤19/20) (by norm_num) hm).trans
        (by simpa only [Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using
          (Rat.cast_le (K:=ℝ) |>.mpr (by decide +kernel : (19/20:ℚ)^299≤1/10000))))
  have ord : ∏j,‖z j‖≤1 := by
    have h := prod_le_mean_pow Finset.univ (fun j=>‖z j‖) (by simp) (fun _ _=>norm_nonneg _)
    simpa [v.total,div_self (by positivity : (m:ℝ)+1≠0)] using h
  have e := physical_joint_product_bound hm0 z i v.mark_eq q ord
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le,one_mul] at e
  have nn := hμ.trans_le (Complex.re_le_norm (mean q))
  have jg : a*‖J‖≤1/10000 := ((mul_le_mul_iff_right₀ nn).mp (by linarith only [e] :
    ‖mean q‖*(a*‖J‖)≤‖mean q‖*(Real.sqrt (secondMoment q))^m)).trans gain
  have mn : ‖M‖≤a*(m:ℝ) := by
    rw [Me,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le]
    exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (by simpa using Finset.sum_le_sum (s:=Finset.univ) fun j _=>qn j)) hp.le
  have sqw : Real.sqrt (a^2*W)≤a*(m:ℝ) := (Real.sqrt_le_left (by positivity)).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_left hwm (sq_nonneg a),mul_le_mul_of_nonneg_left
      (show (m:ℝ)≤(m:ℝ)^2 by nlinarith only [mp,mr,sq_nonneg ((m:ℝ)-1)]) (sq_nonneg a)])
  have jprice : (Real.sqrt (a^2*W)+‖M‖)*‖J‖/((m:ℝ)+1)≤1/1000 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right (add_le_add sqw mn) (norm_nonneg J),
      mul_le_mul_of_nonneg_left jg mp.le,mp]
  have endcap := (terminal_half_from300 hm v ζ hζ ha hA (t:=1) (by norm_num) le_rfl).1
  have end0 : Real.exp (-(m:ℝ)/12)≤1/1000 := by
    rw [show -(m:ℝ)/12= -((m:ℝ)/12) by ring,Real.exp_neg,←one_div]
    have he := exp_lower_quadratic_after_nat (x:=(7:ℝ)) 7 (by norm_num)
    norm_num at he
    exact one_div_le_one_div_of_le (by norm_num) ((by linarith only [he] : (1000:ℝ)≤Real.exp 7).trans
      (Real.exp_le_exp.mpr (by linarith only [mr])))
  linarith only [endcap.trans end0,jprice,price]

end Borcea.EndpointShape
