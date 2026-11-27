import Borcea.EndpointCompactShape
import Borcea.EndpointShiftedProduct
import Borcea.EndpointMiddleDecay

namespace Borcea
open BorceaVariance

/-- A dispersed system on the compact annulus cannot have reciprocal drift
at least ten to the negative eighth power. -/
theorem EndpointViolation.compact_shifted_from_10pow31 {m : ℕ} (hm : 10^31 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots)
    (ha : 1/1000 ≤ a) (hA : a ≤ 6) (hdr : 1/10^8 ≤ (mean (reciprocalFamily a ζ)).re)
    (hdev : a*secondMoment (reciprocalFamily a ζ)/4 ≤ (∑ j, |‖z j‖-1|)/((m:ℝ)+1)) : False := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let ε : ℝ := 1/10^9
  let d : ℝ := 1/10^8
  let h := a-ε
  let b := h*d/2
  let k := 1-ε*d^2/(2*a)
  have hm0 : 0 < m := by omega
  have hmR : (10:ℝ)^31 ≤ m := by exact_mod_cast hm
  have hmp : 0 < (m:ℝ) := by exact_mod_cast hm0
  have ha0 := v.radius_pos
  have hf j : 1 < ‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
  have hq j : ‖q j‖ ≤ 1 := by
    change ‖((a:ℂ)-ζ j)⁻¹‖ ≤ 1
    rw [norm_inv]; exact inv_le_one_of_one_le₀ (hf j).le
  have hs := (secondMoment_reciprocal_lt_one hm0 a ζ hf).le
  have hslo : 1/(1+a)^2 ≤ s := by
    have lo := v.floor
    rw [← hζ,v.mark_eq] at lo
    simpa [s,q,secondMoment,QuadraticTangZhang.secondMoment,reciprocalFamily,List.sum_ofFn,
      Function.comp_def,Complex.normSq_eq_norm_sq,dist_eq_norm,←inv_pow] using lo
  have hω : 1/5000 ≤ (∑ j, |‖z j‖-1|)/((m:ℝ)+1) := by
    have hden : 0 < (1+a)^2 := by positivity
    have h1 := (div_le_iff₀ hden).mp hslo
    have h2 : (1+a)^2 ≤ 1008*a := by
      nlinarith only [ha,mul_le_mul_of_nonneg_right hA ha0.le]
    change a*s/4 ≤ _ at hdev
    nlinarith only [h1,mul_le_mul_of_nonneg_right h2 (QuadraticTangZhang.secondMoment_nonneg q),hdev]
  have hM := endpoint_shifted_product (by omega : 0<m+1) z v.total
    (ε:=ε) (ω:=1/5000) (by norm_num [ε]) (by norm_num [ε]) (by norm_num)
    (by simpa only [Nat.cast_add,Nat.cast_one] using hω) (by norm_num [ε]) (by push_cast; linarith)
  have hM' : ‖(rootPoly z).eval ((a-h:ℝ):ℂ)‖ ≤ 1/2 := by
    rw [show a-h=ε by dsimp [h]; ring]
    simpa only [rootPoly,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,norm_prod] using hM
  have hEnd : factorMean q a 1 ≤ 1 := by
    simpa only [factorMean,Complex.ofReal_one,mul_one,div_le_one hmp,q] using
      (show (∑ j, ‖1-(a:ℂ)*q j‖) ≤ m from v.segment_factor_budget hm0 ζ hζ v.radius_pos.le le_rfl)
  have ⟨shape,he⟩ := compact_drift_shape hm0 q (ε:=ε) (d:=d) (by norm_num [d]) (by norm_num [d])
    (by norm_num [ε]) (by dsimp [d,ε]; linarith) (by dsimp [ε]; linarith) hdr hs hEnd
    (by dsimp [d]; linarith)
  have hk0 : 0 ≤ k := (factorMean_nonneg q h 1).trans he
  have hgap : 1/10^27 ≤ 1-k := by
    dsimp only [k]; rw [sub_sub_cancel,le_div_iff₀ (by positivity)]
    dsimp only [ε,d]; linarith
  have hk1 : k ≤ 1 := by linarith
  have ht := compact_terminal_small hm hk0 hgap
  have hpow : k^m ≤ 1/1000 := (pow_le_pow_of_le_one hk0 hk1 (Nat.sub_le m 1)).trans
    ((le_mul_of_one_le_left (pow_nonneg hk0 _) (by linarith : 1 ≤ (m:ℝ))).trans ht)
  have hh : 0 < h := by dsimp [h,ε]; linarith
  have h6 : h ≤ 6 := by dsimp [h,ε]; linarith
  have hb : 0 < b := by dsimp [b,d]; positivity
  have hb1 : b ≤ 1 := by dsimp [b,d]; linarith
  have hi := inner_piecewise_integral (by omega : 2≤m) q hq h hb hb1 hk0 shape
  have hfirst : 1/(b^2*((m:ℝ)+1)) ≤ 1/1000 := by
    rw [div_le_iff₀ (by positivity)]
    have hbnd : 1/(10:ℝ)^12 ≤ b := by dsimp [b,h,ε,d]; linarith
    have hsq := pow_le_pow_left₀ (by norm_num : 0 ≤ 1/(10:ℝ)^12) hbnd 2
    have hprod := mul_le_mul hsq (show (10:ℝ)^31≤(m:ℝ)+1 by linarith)
      (by norm_num) (sq_nonneg b)
    nlinarith only [hprod]
  have hI : (∫ t in (0:ℝ)..1,t*directMajorant q h t) ≤ 2/1000 := by linarith only [hi,hfirst,ht]
  have hrem := (mul_le_mul_of_nonneg_left hI (sq_nonneg h)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.le h6 2) (by norm_num : 0 ≤ (2:ℝ)/1000))
  have htest := v.shifted_primitive_test hm0 ζ hζ hh.le he hM'
  change 1 ≤ k^m+1/2+h^2*(∫ t in (0:ℝ)..1,t*directMajorant q h t) at htest
  linarith only [htest,hpow,hrem]

end Borcea
