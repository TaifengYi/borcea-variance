import Borcea.EndpointTenthSignedPrimitive
import Borcea.EndpointMiddleAdjointCells
import Borcea.EndpointBridgeDeterminantShift

namespace Borcea
open BorceaVariance MeasureTheory Set

/-- Integrating on a normalized time bin preserves its exact first moment. -/
theorem middle_direct_quadrature (F : ℝ→ℝ) (hf : Continuous F)
    {L : ℕ} (x U : ℕ→ℝ) (x0 : x 0=0) (x1 : x L=1)
    (hx0 : ∀j<L,0≤x j) (hx : ∀j<L,x j≤x (j+1))
    (hc : ∀j<L,∀t∈Icc (x j) (x (j+1)),F t≤U j) :
    (∫t in (0:ℝ)..1,t*F t) ≤ ∑j∈Finset.range L,(x (j+1)^2-x j^2)/2*U j := by
  let G (t : ℝ) := t*F t
  have hg : Continuous G := continuous_id.mul hf
  have hs := intervalIntegral.sum_integral_adjacent_intervals (μ:=volume) (a:=x) (n:=L)
    (fun j _ => hg.intervalIntegrable (x j) (x (j+1)))
  rw [x0,x1] at hs
  change (∫t in (0:ℝ)..1,G t) ≤ _
  rw [←hs]; apply Finset.sum_le_sum
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have h := intervalIntegral.integral_mono_on (μ:=volume) (hx j hj')
    (hg.intervalIntegrable _ _) ((continuous_id.mul_const (U j)).intervalIntegrable _ _)
    (fun t ht => mul_le_mul_of_nonneg_left (hc j hj' t ht) ((hx0 j hj').trans ht.1))
  simpa only [intervalIntegral.integral_mul_const,id_eq,integral_id] using h

/-- The reciprocal determinant gives the degree-dependent multiplier on
both median endpoint terms. -/
theorem EndpointViolation.reciprocal_determinant_gain {m : ℕ} (hm : 0<m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    ((m:ℝ)+1)/‖(rootPoly z).derivative.eval (z i)‖ ≤ (Real.sqrt (secondMoment (reciprocalFamily a ζ)))^m := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let D := ‖(rootPoly z).derivative.eval (z i)‖
  have hD : 0<D := norm_pos_iff.mpr v.simple
  have h := reciprocal_second_moment_lower (by omega : 2≤m+1) z (z i)
  rw [←hζ] at h
  have hp : (((m:ℝ)+1)/D)^2≤s^m := by
    conv_rhs at h => rw [v.mark_eq]
    simpa [q,s,D,secondMoment,QuadraticTangZhang.secondMoment,reciprocalFamily,
      Complex.normSq_eq_norm_sq,List.map_ofFn,List.sum_ofFn,Function.comp_def,dist_eq_norm,inv_pow,div_pow] using h
  apply (sq_le_sq₀ (a:=((m:ℝ)+1)/D) (by positivity) (pow_nonneg (Real.sqrt_nonneg _) _)).mp
  rw [←pow_mul,Nat.mul_comm m 2,pow_mul,Real.sq_sqrt (QuadraticTangZhang.secondMoment_nonneg q)]
  exact hp

/-- Direct half of the archived compact degree / radius / moment rectangle test.
The price E bounds the signed median boundary divided by the degree. -/
theorem EndpointViolation.marked_direct_finite_row {m L : ℕ} (hm : 0<m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (x O : ℕ→ℝ) (x0 : x 0=0) (x1 : x L=1)
    (hx0 : ∀j<L,0≤x j) (hx : ∀j<L,x j≤x (j+1)) {G E : ℝ} :
    let q := reciprocalFamily a ζ
    let P := rootPoly z
    (Real.sqrt (secondMoment q))^m≤G →
    ‖P.derivative.eval 0-(m:ℂ)*mean q*P.eval 0‖/((m:ℝ)+1)≤E →
    (∀j<L,∀t∈Icc (x j) (x (j+1)),directMajorant q a t≤O j) →
    G*E+a^2*(∑j∈Finset.range L,(x (j+1)^2-x j^2)/2*O j)<1 → False := by
  intro q P hG hE hO hlt
  have h := v.shifted_primitive_signed_exact hm ζ hζ a
  dsimp only at h
  rw [sub_self,Complex.ofReal_zero] at h
  let B := ‖P.derivative.eval 0-(m:ℂ)*mean q*P.eval 0‖
  let n := (m:ℝ)+1
  let D := ‖P.derivative.eval (z i)‖
  have hn : 0<n := by dsimp [n]; positivity
  have hD : 0<D := norm_pos_iff.mpr v.simple
  have hr : n/D≤G := (v.reciprocal_determinant_gain hm ζ hζ).trans hG
  have hB : 0≤B := norm_nonneg _
  have hBE : B/n≤E := hE
  have hE0 : 0≤E := (div_nonneg hB hn.le).trans hBE
  have hcost : B/D≤G*E := by
    rw [show B/D=n/D*(B/n) by field_simp]
    exact mul_le_mul hr hBE (div_nonneg hB hn.le) ((div_nonneg hn.le hD.le).trans hr)
  have hquad := middle_direct_quadrature _ (by unfold directMajorant; fun_prop) x O x0 x1 hx0 hx hO
  change 1≤B/D+a^2*(∫t in (0:ℝ)..1,t*directMajorant q a t) at h
  linarith only [h,hcost,mul_le_mul_of_nonneg_left hquad (sq_nonneg a),hlt]

/-- An unconditional boundary price for each direct bin, obtained by testing
the signed boundary against the Gaussian bound for the median polynomial. -/
theorem EndpointViolation.direct_gaussian_boundary {m : ℕ}
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (q : Fin m→ℂ) {ρ : ℝ} (hρ : 0<ρ) (hρu : ρ≤6/25) :
    let P := rootPoly z
    ‖P.derivative.eval 0-(m:ℂ)*mean q*P.eval 0‖ ≤
      Real.exp (((m:ℝ)+1)*ρ^2/2)*probePick ((m:ℝ)*‖mean q‖) (1/ρ) := by
  intro P
  have h := normalized_gaussian_derivative z v.total v.median 0 (-((m:ℂ)*mean q)) 1 hρ
    (by simpa using hρu)
  simpa only [norm_zero,Nat.cast_add,Nat.cast_one,map_zero,mul_zero,zero_pow (by decide : 2≠0),
    zero_add,add_zero,norm_neg,norm_mul,Complex.norm_natCast,norm_one,one_mul,neg_mul,
    sub_eq_add_neg,add_comm] using h

/-- The joint median energy gives the sharp direct boundary factor on
a rectangle with mean-reciprocal upper bound b. -/
theorem direct_median_pair_boundary {n m : ℝ} {P D μ : ℂ} {b : ℝ}
    (hn : 0<n) (hm : 0≤m) (hmn : m≤n) (hμ : ‖μ‖≤b)
    (hp : ‖P‖^2+‖D‖^2/n≤1) :
    ‖D-(m:ℂ)*μ*P‖/n ≤ Real.sqrt (1/n+b^2) := by
  have hb : 0≤b := (norm_nonneg μ).trans hμ
  have hs := norm_sub_le D ((m:ℂ)*μ*P)
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hm] at hs
  have hp0 := norm_nonneg P
  have hd0 := norm_nonneg D
  have hprice : ‖D-(m:ℂ)*μ*P‖/n ≤ ‖D‖/n+b*‖P‖ := by
    apply (div_le_iff₀ hn).mpr
    have h := mul_le_mul_of_nonneg_right (mul_le_mul hmn hμ (norm_nonneg _) hn.le) hp0
    nlinarith only [hs,h,div_mul_cancel₀ ‖D‖ hn.ne']
  apply hprice.trans
  apply (Real.le_sqrt (add_nonneg (div_nonneg hd0 hn.le) (mul_nonneg hb hp0))
    (add_nonneg (one_div_nonneg.mpr hn.le) (sq_nonneg b))).mpr
  have h := mul_le_mul_of_nonneg_right hp (add_nonneg (one_div_nonneg.mpr hn.le) (sq_nonneg b))
  have hcs : (‖D‖/n+b*‖P‖)^2 ≤ (‖P‖^2+‖D‖^2/n)*(1/n+b^2) := by
    have he : (‖P‖^2+‖D‖^2/n)*(1/n+b^2)-(‖D‖/n+b*‖P‖)^2=(‖P‖-b*‖D‖)^2/n := by ring
    linarith only [he,div_nonneg (sq_nonneg (‖P‖-b*‖D‖)) hn.le]
  simpa only [one_mul] using hcs.trans h

end Borcea
