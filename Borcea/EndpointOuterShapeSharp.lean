import Borcea.EndpointOuterShapeBoundary
import Borcea.EndpointMedianEnergy
import Borcea.EndpointUnitSectorPhysical

namespace Borcea
open BorceaVariance MeasureTheory

theorem EndpointViolation.marked_gaussian_adjoint_price_of_unit {m : ℕ}
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {W : ℝ} (hW : 0<W)
    (hM : 0≤(∑j,(a:ℂ)*reciprocalFamily a ζ j).re)
    (hQ : 54/100*W≤(∑j,((a:ℂ)*reciprocalFamily a ζ j)^2).re)
    (hN : ‖∑j,((a:ℂ)*reciprocalFamily a ζ j)^2‖≤W) :
    (unit : (Real.sqrt W+‖∑j,(a:ℂ)*reciprocalFamily a ζ j‖)*
      ‖markedGaussianAdjoint (∑j,(a:ℂ)*reciprocalFamily a ζ j) (∑j,((a:ℂ)*reciprocalFamily a ζ j)^2) 0‖≥1) →
    let q := reciprocalFamily a ζ
    1 ≤ (23/5)*‖originProduct q a 1‖ +
      (Real.sqrt W+‖∑j,(a:ℂ)*q j‖)*‖jointProduct (fun k => z (i.succAbove k)) q‖/((m:ℝ)+1) +
      (23/5)*a^3*(∫t in (0:ℝ)..1,t^2*directMajorant q a t) := by
  intro unit
  let q := reciprocalFamily a ζ
  let M := ∑j,(a:ℂ)*q j
  let Q := ∑j,((a:ℂ)*q j)^2
  let K := markedGaussianAdjoint M Q
  let V := Real.sqrt W+‖M‖
  let P := ‖originProduct q a 1‖
  let J := ‖jointProduct (fun k => z (i.succAbove k)) q‖
  have hp := v.radius_pos
  have hv : 0≤V := add_nonneg (Real.sqrt_nonneg W) (norm_nonneg M)
  have low := unit
  have up (t : ℝ) (ht : 0≤t) : V*‖K t‖≤23/5 := markedGaussianAdjoint_weight M Q hW hM hQ hN ht
  have hk : Continuous K := continuous_iff_continuousAt.mpr fun t => (markedGaussianAdjoint_deriv M Q t).continuousAt
  have iBound : V*(∫t in (0:ℝ)..1,t^2*directMajorant q a t*‖K t‖) ≤
      (23/5)*(∫t in (0:ℝ)..1,t^2*directMajorant q a t) := by
    rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by norm_num)
      ((by unfold directMajorant; fun_prop : Continuous (fun t : ℝ => V*(t^2*directMajorant q a t*‖K t‖))).intervalIntegrable _ _)
      ((by unfold directMajorant; fun_prop : Continuous (fun t : ℝ => (23/5)*(t^2*directMajorant q a t))).intervalIntegrable _ _)
    intro t ht
    have h := mul_le_mul_of_nonneg_right (up t ht.1) (show 0≤t^2*directMajorant q a t by unfold directMajorant; positivity)
    linarith only [h]
  have h := v.marked_gaussian_adjoint_necessary ζ hζ
  change ‖K 0‖≤P*‖K 1‖+J/((m:ℝ)+1)+a^3*(∫t in (0:ℝ)..1,t^2*directMajorant q a t*‖K t‖) at h
  change 1≤V*‖K 0‖ at low
  change 1≤23/5*P+V*J/((m:ℝ)+1)+23/5*a^3*(∫t in (0:ℝ)..1,t^2*directMajorant q a t)
  rw [mul_div_assoc]
  nlinarith only [low,mul_le_mul_of_nonneg_left h hv,
    mul_le_mul_of_nonneg_right (up 1 (by norm_num)) (show 0≤P from norm_nonneg _),
    mul_le_mul_of_nonneg_left iBound (pow_nonneg hp.le 3)]


namespace EndpointShape

theorem outer_gain {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 9/4≤a) : (Real.sqrt (secondMoment (reciprocalFamily a ζ)))^m≤1/10000 := by
  let q := reciprocalFamily a ζ
  have hp := v.radius_pos
  have hm0 : 0<m := by omega
  have mp : 0<(m:ℝ) := by exact_mod_cast hm0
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
  exact gain

theorem direct_outer_floor {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 9/4≤a) : 998/1000≤a^2*(∫t in (0:ℝ)..1,t*directMajorant (reciprocalFamily a ζ) a t) := by
  let q := reciprocalFamily a ζ
  let P := rootPoly z
  let D := ‖P.derivative.eval (z i)‖
  let B := ‖P.derivative.eval 0-(m:ℂ)*mean q*P.eval 0‖
  let n := (m:ℝ)+1
  have hm0 : 0<m := by omega
  have hn : 0<n := by dsimp [n];positivity
  have hD : 0<D := norm_pos_iff.mpr v.simple
  have far j : 1<‖(a:ℂ)-ζ j‖ := by
    have mem : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots mem)
  have nmean := QuadraticTangZhang.norm_meanComplex_le_one hm0 q (secondMoment_reciprocal_lt_one hm0 a ζ far).le
  have b := v.direct_sharp_boundary (by omega) q nmean
  have h : Real.sqrt (1/((m:ℝ)+1)+1^2)≤2 := (Real.sqrt_le_left (by norm_num)).mpr (by
    have h := (div_le_one (by positivity : (0:ℝ)<m+1)).mpr (by linarith only [Nat.cast_nonneg (α:=ℝ) m] : (1:ℝ)≤m+1)
    linarith only [h])
  have bn : B/n≤2 := b.trans h
  have gain : n/D≤1/10000 := (v.reciprocal_determinant_gain hm0 ζ hζ).trans (outer_gain hm v ζ hζ ha)
  have cost : B/D≤1/10000*2 := by
    rw [show B/D=n/D*(B/n) by field_simp]
    exact mul_le_mul gain bn (div_nonneg (norm_nonneg _) hn.le) (by norm_num)
  have H := v.shifted_primitive_signed_exact hm0 ζ hζ a
  dsimp only at H
  rw [sub_self,Complex.ofReal_zero] at H
  change 1≤B/D+_ at H
  linarith only [H,cost]

theorem adjoint_outer_unit_floor {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 9/4≤a) (hA : a≤6) (hμ : 1/100≤(mean (reciprocalFamily a ζ)).re)
    (hJ : let q := reciprocalFamily a ζ
      (∑j,(q j).im^2)≤23/100*(∑j,‖q j‖^2)) :
    99/100≤23/5*a^3*(∫t in (0:ℝ)..1,t^2*directMajorant (reciprocalFamily a ζ) a t) := by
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
  have lower := v.marked_unit_sector hm0 ζ hζ (r:=1/50) (c:=54/100) (by norm_num) (by norm_num)
    (by nlinarith only [mul_le_mul ha hμ (by norm_num) hp.le]) (by norm_num)
    (by
      have z : (1/10:ℝ)≤Real.sqrt ((1/50)*(2-1/50)) := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
      linarith only [z]) (by change (∑j,(q j).im^2)≤23/100*W at hJ;linarith only [hJ])
  have price := v.marked_gaussian_adjoint_price_of_unit ζ hζ (W:=a^2*W) (by positivity) Mp Qr Qn lower
  change _≤23/5*‖originProduct q a 1‖+(Real.sqrt (a^2*W)+‖M‖)*‖J‖/((m:ℝ)+1)+_ at price
  have gain := outer_gain hm v ζ hζ ha
  have far j : 1<‖(a:ℂ)-ζ j‖ := by
    have mem : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots mem)
  have qn j : ‖q j‖≤1 := (norm_inv _).trans_le (inv_le_one_of_one_le₀ (far j).le)
  have ord : ∏j,‖z j‖≤1 := by
    have h := prod_le_mean_pow Finset.univ (fun j=>‖z j‖) (by simp) (fun _ _=>norm_nonneg _)
    simpa [v.total,div_self (by positivity : (m:ℝ)+1≠0)] using h
  have e := physical_joint_product_bound hm0 z i v.mark_eq q ord
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le,one_mul] at e
  have nn := (show 0<(mean q).re by linarith only [hμ]).trans_le (Complex.re_le_norm (mean q))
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


end EndpointShape
end Borcea
