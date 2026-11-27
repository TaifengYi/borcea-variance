import Borcea.EndpointMidModerateMass
import Borcea.EndpointSharpDerivativeGain

namespace Borcea.EndpointShape
open BorceaVariance MeasureTheory

theorem mid_adjoint_floor {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 3/2≤a) (hA : a≤9/4) (hμ : 1/100≤(mean (reciprocalFamily a ζ)).re)
    (moderate : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ))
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
  have lower := v.marked_unit_sector hm0 ζ hζ (r:=1/100) (c:=54/100) (by norm_num) (by norm_num)
    (by nlinarith only [mul_le_mul ha hμ (by norm_num) hp.le]) (by norm_num)
    (by
      have z : (1/10:ℝ)≤Real.sqrt ((1/100)*(2-1/100)) := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
      linarith only [z]) (by change (∑j,(q j).im^2)≤23/100*W at hJ;linarith only [hJ])
  have price := v.marked_gaussian_adjoint_price_of_unit ζ hζ (W:=a^2*W) (by positivity) Mp Qr Qn lower
  change _≤23/5*‖originProduct q a 1‖+(Real.sqrt (a^2*W)+‖M‖)*‖J‖/((m:ℝ)+1)+_ at price
  have gain := moderate_annulus_gain hm (moderate_annulus_mass hm0 v ζ hζ ha hA moderate).2.2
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
  have endcap := v.sharp_derivative_product_cap (by omega) ζ hζ
  have unit : 1≤Real.sqrt ((m:ℝ)+1) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith only [mr])
  have bnd := mul_le_mul_of_nonneg_left unit (norm_nonneg (originProduct q a 1))
  change ‖originProduct q a 1‖*Real.sqrt ((m:ℝ)+1)≤_ at endcap
  linarith only [bnd,endcap,gain,jprice,price]

#print axioms mid_adjoint_floor
end Borcea.EndpointShape