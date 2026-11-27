import Borcea.EndpointTenthCells
import Borcea.EndpointTenthAngularProduct

namespace Borcea
open BorceaVariance Set

theorem EndpointViolation.tenth_cell_envelopes {m : ℕ} (hm : 148≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : a≤1/10) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hI' : 75/1000 ≤ (∑ j,(reciprocalFamily a ζ j).im^2)/(m:ℝ))
    {b : TenthCells.Box} {p : TenthCells.Probe} (hg : TenthCells.Good b p) (hR : a≤(p.R:ℝ)) :
    let q := reciprocalFamily a ζ
    let I := (∑ j,(q j).im^2)/(m:ℝ)
    let X := (m:ℝ)*a^2
    (∀ t ∈ Icc (0:ℝ) 1, ‖originProduct q a t‖ ≤ Real.exp (-(X*((p.e:ℝ)*I*t*(1-t))))) ∧
    (∀ t ∈ Icc (0:ℝ) 1, ‖originProduct q a t‖ ≤ Real.exp (-(X*((p.d:ℝ)*I*t+((p.c:ℝ)-I)*t^2)))) := by
  let q := reciprocalFamily a ζ
  let J := ∑ j, (q j).im^2
  let W := ∑ j, ‖q j‖^2
  let I := J/(m:ℝ)
  have hm0 : 0<m := by omega
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm0
  have ha0 := v.radius_pos
  have hq j : ‖q j‖≤1 := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    have h := v.outside _ (Polynomial.isRoot_of_mem_roots hj)
    change ‖((a:ℂ)-ζ j)⁻¹‖≤1
    rw [norm_inv]; exact inv_le_one_of_one_le₀ (by simpa only [v.mark_eq,dist_eq_norm] using h.le)
  obtain ⟨hw,hfloor,_,hang,hc,_,_⟩ := v.gaussian_reciprocal_moments hm0 ζ hζ
  change W≤m at hw
  change (m:ℝ)≤(1+a)^2*W at hfloor
  change a*J≤2*(1+a)*(∑ j,q j).re at hang
  have hJ : J=(m:ℝ)*I := by dsimp only [I]; field_simp
  have hJ1 : I ≤ 1 := by
    apply (div_le_one hmR).mpr
    apply le_trans _ hw
    apply Finset.sum_le_sum
    intro j _
    calc (q j).im^2 = |(q j).im|^2 := (sq_abs _).symm
         _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
  have hI0 : 75/1000 ≤ I := hI'
  have hW0 : 0≤W := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hmoment := v.inner_reciprocal_moment hm (by linarith) ζ hζ
  have hlog : 1 ≤ Real.log ((m:ℝ)+1) := (Real.le_log_iff_exp_le (by positivity)).mpr
    (Real.exp_one_lt_three.le.trans (by exact_mod_cast (by omega : 3≤m+1)))
  have hpositive : 0 ≤ secondMoment q-1+Real.log (1+a^2) := nonneg_of_mul_nonneg_right
    ((show 0 ≤ 2*(Real.log ((m:ℝ)+1)-1) by linarith).trans hmoment) hmR
  have hlog' := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+a^2)
  obtain ⟨_,_,hR0,hR1,_,hd,hc,he,hd1,hc1,he1,_⟩ := hg
  have hR0' : 0≤(p.R:ℝ) := ha0.le.trans hR
  have hR1' : (p.R:ℝ)≤1/10 := by simpa using (Rat.cast_le (K:=ℝ)).mpr hR1
  have hden : 0<1-(p.R:ℝ) := by linarith
  have hden3 : 0<3*(1-(p.R:ℝ)) := by positivity
  have hc1' : 2*((p.c:ℝ)+p.R/(3*(1-(p.R:ℝ))))≤1-(p.R:ℝ)^2 := by exact_mod_cast hc1
  have hW : 2*((p.c:ℝ)+p.R/(3*(1-(p.R:ℝ))))*(m:ℝ) ≤ W := by
    have hslow : 2*((p.c:ℝ)+p.R/(3*(1-(p.R:ℝ)))) ≤ secondMoment q := by
      nlinarith only [hpositive,hlog',hc1',pow_le_pow_left₀ ha0.le hR 2]
    rw [show W=(m:ℝ)*secondMoment q from sum_sq_eq_card_mul_secondMoment hm0 q]
    nlinarith only [mul_le_mul_of_nonneg_left hslow hmR.le]
  have hd' : 0≤(p.d:ℝ) := by exact_mod_cast hd
  have hd1' : 2*(1+(p.R:ℝ))*p.d≤1 := by exact_mod_cast hd1
  have hμ : (p.d:ℝ)*a*((m:ℝ)*I) ≤ ∑ j,(q j).re := by
    rw [←hJ,←Complex.re_sum]
    have hJ0 : 0≤J := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
    have hM : 0≤(∑j,q j).re := nonneg_of_mul_nonneg_right
      ((mul_nonneg ha0.le hJ0).trans hang) (by positivity)
    have hdA : 2*(1+a)*(p.d:ℝ)≤1 := by nlinarith only [hd1',mul_le_mul_of_nonneg_right hR hd']
    nlinarith only [mul_le_mul_of_nonneg_left hang hd',mul_le_mul_of_nonneg_right hdA hM]
  have hend : factorMean q a 1 ≤ 1 := by
    simpa only [factorMean,Complex.ofReal_one,mul_one,div_le_one hmR,q] using
      (show (∑ j, ‖1-(a:ℂ)*reciprocalFamily a ζ j‖) ≤ m from
        v.segment_factor_budget hm0 ζ hζ ha0.le le_rfl)
  constructor
  · intro t ht
    have hmean := endpoint_angular_factor_cap hm0 q hq ha0.le (K:=2*(1+(p.R:ℝ)))
      (c:=(p.e:ℝ)) (by linarith) (by exact_mod_cast he) (by exact_mod_cast he1) hend
      (I:=I) (by change I*(m:ℝ)≤J; rw [hJ,mul_comm]) ht.1 ht.2
    have hf := originProduct_endpoint_bound hm0 q (a*t)
      (show factorMean q (a*t) 1 ≤ _ by simpa [factorMean,Complex.ofReal_mul] using hmean)
    have hexp := Real.add_one_le_exp (-((p.e:ℝ)*I*a^2*t*(1-t)))
    have hb := (factorMean_nonneg q a t).trans hmean
    have hp := pow_le_pow_left₀ hb (show 1-(p.e:ℝ)*I*a^2*t*(1-t) ≤
      Real.exp (-((p.e:ℝ)*I*a^2*t*(1-t))) by linarith only [hexp]) m
    have hh := hf.trans hp
    rw [←Real.exp_nat_mul] at hh
    have hEq : originProduct q (a*t) 1 = originProduct q a t := by
      simp [originProduct,QuadraticTangZhang.originProduct,Complex.ofReal_mul]
    rw [hEq] at hh
    apply hh.trans_eq
    congr 1
    change (m:ℝ)*(-((p.e:ℝ)*I*a^2*t*(1-t))) = _
    ring
  · intro t ht
    have hK : 1≤1/(1-(p.R:ℝ))*(1-a) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hden]
      linarith
    have hη : 1/(1-(p.R:ℝ))*a≤3*((p.R:ℝ)/(3*(1-(p.R:ℝ)))) := by
      field_simp
      nlinarith
    exact small_angular_signed_core q hq ha0.le (by linarith) (K:=1/(1-(p.R:ℝ))) (by positivity) hK
      (η:=(p.R:ℝ)/(3*(1-(p.R:ℝ)))) hη ht.1 ht.2 hJ hW hμ

end Borcea




