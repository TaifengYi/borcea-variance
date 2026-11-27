import Borcea.EndpointOuterShapeSharp

namespace Borcea.OuterPade
open BorceaVariance MeasureTheory

theorem boundary {m : ℕ} (hm : 299≤m) {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ}
    (v : EndpointViolation z i a) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 9/4≤a) (hA : a≤6) (hμ : 1/100≤(mean (reciprocalFamily a ζ)).re) :
    let q := reciprocalFamily a ζ
    let N := a^2*∑j,‖q j‖^2
    let M := ∑j,(a:ℂ)*q j
    ‖originProduct q a 1‖≤1/1000 ∧
      (Real.sqrt N+‖M‖)*‖jointProduct (fun k=>z (i.succAbove k)) q‖/((m:ℝ)+1)≤1/1000 := by
  let q := reciprocalFamily a ζ
  let W := ∑j,‖q j‖^2
  let M := ∑j,(a:ℂ)*q j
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
  have gain := EndpointShape.outer_gain hm v ζ hζ ha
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
  have endcap := (EndpointShape.terminal_half_from300 hm v ζ hζ ha hA (t:=1) (by norm_num) le_rfl).1
  have end0 : Real.exp (-(m:ℝ)/12)≤1/1000 := by
    rw [show -(m:ℝ)/12= -((m:ℝ)/12) by ring,Real.exp_neg,←one_div]
    have he := exp_lower_quadratic_after_nat (x:=(7:ℝ)) 7 (by norm_num)
    norm_num at he
    exact one_div_le_one_div_of_le (by norm_num) ((by linarith only [he] : (1000:ℝ)≤Real.exp 7).trans
      (Real.exp_le_exp.mpr (by linarith only [mr])))

  exact ⟨endcap.trans end0,jprice⟩

theorem necessary_weighted {m : ℕ} (hm : 299≤m) {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ}
    (v : EndpointViolation z i a) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 9/4≤a) (hA : a≤6) (hμ : 1/100≤(mean (reciprocalFamily a ζ)).re) :
    let q := reciprocalFamily a ζ
    let N := a^2*∑j,‖q j‖^2
    let M := ∑j,(a:ℂ)*q j
    let Q := ∑j,((a:ℂ)*q j)^2
    let H := Real.sqrt N+‖M‖
    let K := markedGaussianAdjoint M Q
    1≤H*‖K 0‖ → H*‖K 1‖≤9 →
    99/100≤a^3*(∫t in (0:ℝ)..1,t^2*(directMajorant q a t*(H*‖K t‖))) := by
  intro q N M Q H K low high
  let P := ‖originProduct q a 1‖
  let J := ‖jointProduct (fun k=>z (i.succAbove k)) q‖
  have hp := v.radius_pos
  have hn : 0≤H := add_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  obtain ⟨endcap,jprice⟩ := boundary hm v ζ hζ ha hA hμ
  change P≤1/1000 at endcap
  change H*J/((m:ℝ)+1)≤1/1000 at jprice
  have nec := v.marked_gaussian_adjoint_necessary ζ hζ
  change ‖K 0‖≤P*‖K 1‖+J/((m:ℝ)+1)+a^3*(∫t in (0:ℝ)..1,t^2*directMajorant q a t*‖K t‖) at nec
  have endprice := mul_le_mul endcap high (mul_nonneg hn (norm_nonneg _)) (by norm_num : (0:ℝ)≤1/1000)
  have eq : (∫t in (0:ℝ)..1,t^2*(directMajorant q a t*(H*‖K t‖))) =
      H*(∫t in (0:ℝ)..1,t^2*directMajorant q a t*‖K t‖) := by
    rw [←intervalIntegral.integral_const_mul];apply intervalIntegral.integral_congr
    intro t _;ring
  rw [eq]
  rw [mul_div_assoc] at jprice
  nlinarith only [low,mul_le_mul_of_nonneg_left nec hn,endprice,jprice]

end Borcea.OuterPade
