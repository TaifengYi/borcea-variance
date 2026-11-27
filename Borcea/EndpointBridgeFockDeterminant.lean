import Borcea.EndpointBridgeFockNineteen
import Borcea.EndpointSmallDrift300

namespace Borcea.CompactFock
open BorceaVariance
open scoped ComplexConjugate

theorem fock_marked_derivative {m : ℕ} {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ}
    (v : EndpointViolation z i a) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    ‖(rootPoly z).derivative.eval (z i)‖=((m:ℝ)+1)*(∏j,‖(a:ℂ)-ζ j‖) := by
  rw [norm_derivative_eq_critical_product,←hζ,v.mark_eq]
  simp only [Multiset.map_coe,Multiset.prod_coe,List.map_ofFn,List.prod_ofFn,
    Nat.cast_add,Nat.cast_one,dist_eq_norm,Function.comp_def]

theorem fock_determinant_limit {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {l c A N U H : ℚ} (hl0 : 0≤(l:ℝ)) (hℓ : (l:ℝ)≤a) (ha : 1/10≤a)
    (hA : a≤A) (hA1 : (A:ℝ)≤1/5) (hN : 0<(N:ℝ)) (hn : (N:ℝ)≤(m:ℝ)+1)
    (hU : (m:ℝ)*a^2≤U) (hu : U≤16) (hH : 0<(H:ℝ))
    (hc : a+1/(((m:ℝ)+1)*a)+1/(m:ℝ)≤(A:ℝ)+c)
    (hP : priceFrom l c A (N*H) U<1) : (∏j,‖(a:ℂ)-ζ j‖)<(H:ℝ) := by
  by_contra! bad
  have hder := fock_marked_derivative v ζ hζ
  apply exclude_from_marked hm v ζ hζ hl0 hℓ ha hA hA1 (N:=N*H) (by push_cast;positivity) _ hU hu hc hP
  rw [hder];push_cast
  exact mul_le_mul hn bad hH.le (hN.le.trans hn)

theorem drift_at_determinant_bound {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : a≤1/5) {H ε : ℝ} (hH : (∏j,‖(a:ℂ)-ζ j‖)≤H)
    (hε : H-H⁻¹≤(m:ℝ)*ε) :
    let μ := mean (reciprocalFamily a ζ)
    let ω := (∑j,|‖z j‖-1|)/((m:ℝ)+1)
    0≤μ.re ∧ μ.re≤3/4*a ∧ |μ.im|≤1 ∧ |μ.im|≤ω+ε := by
  let q := reciprocalFamily a ζ
  let μ := mean q
  let D := ∏j,‖(a:ℂ)-ζ j‖
  let c := (∑j,z j)/((m:ℂ)+1)
  let ω := (∑j,|‖z j‖-1|)/((m:ℝ)+1)
  have hm0 : 0<m := by omega
  have hp : 0<(m:ℝ) := by exact_mod_cast hm0
  have hfar j : 1<‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    simpa only [v.mark_eq,dist_eq_norm] using (v.outside _ (Polynomial.isRoot_of_mem_roots hj))
  have hD : 1≤D := Finset.one_le_prod fun j _=>(hfar j).le
  have hs := (secondMoment_reciprocal_lt_one hm0 a ζ hfar).le
  have hnor := QuadraticTangZhang.norm_meanComplex_le_one hm0 q hs
  have hIm := (Complex.abs_im_le_norm μ).trans hnor
  have hν := (v.gaussian_reciprocal_moments hm0 ζ hζ).2.2.1
  change 0≤(∑ j,q j).re at hν
  rw [sum_eq_card_mul_mean hm0 q] at hν
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] at hν
  have hR := v.fifth_drift_lt_from300 hm ha ζ hζ
  refine ⟨(mul_nonneg_iff_of_pos_left hp).mp hν, hR.le.trans (mul_le_of_le_one_right (by positivity [v.radius_pos]) hs),hIm,?_⟩
  have hcen : ‖c‖≤ω := by
    dsimp only [c,ω]
    rw [norm_div,show ‖(m:ℂ)+1‖=(m:ℝ)+1 by simpa using Complex.norm_natCast (m+1)]
    exact div_le_div_of_nonneg_right (norm_sum_le_radial_deviation z v.median) (by positivity)
  have hdef := signed_centroid_defect hm0 z ζ hζ a (fun j=>(hfar j).le)
  change (m:ℝ)*‖(a:ℂ)-c-conj μ‖≤D-D⁻¹ at hdef
  have hdInv : H⁻¹≤D⁻¹ := by
    rw [←one_div,←one_div];exact one_div_le_one_div_of_le (zero_lt_one.trans_le hD) hH
  have he : ‖(a:ℂ)-c-conj μ‖≤ε := (mul_le_mul_iff_right₀ hp).mp (by linarith only [hdef,hε,hH,hdInv])
  have hci := (Complex.abs_im_le_norm c).trans hcen
  have hd := (Complex.abs_im_le_norm ((a:ℂ)-c-conj μ)).trans he
  simp only [Complex.sub_im,Complex.ofReal_im,Complex.conj_im] at hd
  rw [abs_le] at hd hci ⊢
  exact ⟨by linarith only [hd.1,hci.1],by linarith only [hd.2,hci.2]⟩

end Borcea.CompactFock
