import Borcea.CocircularStability
import Borcea.MarkSeparation
import Borcea.DirectPrimitive
import Borcea.CriticalBudget
import BorceaVariance.SmallDegree.NearEquality

/-! The near-uniform reciprocal estimates are due to Teng Zhang, from
`BorceaVariance.SmallDegree.NearEquality` and its dependencies. We use them for
a physical tuple with product at most one, without the quadratic normalization
of the public theorem. The radial hypotheses are in the ordinary roots. -/

namespace Borcea
open Polynomial BorceaVariance

/-- With centroid-zero critical points, the near-uniform reciprocal rule needs
only an ordinary-root product upper bound of one. -/
theorem small_degree_near_uniform_impossible {m : ℕ} (hm : 3 ≤ m) (hm12 : m ≤ 12)
    (z : Fin (m+1) → ℂ) (i : Fin (m+1)) {a : ℝ} (ha : 0 ≤ a) (hi : z i = (a:ℂ))
    (hd : (rootPoly z).derivative.eval (z i) ≠ 0) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots)
    (hcenter : ∑ j, ζ j = 0) (hfar : ∀ j, 1 < ‖(a:ℂ)-ζ j‖)
    (hM : ∏ j, ‖z j‖ ≤ 1) (hr : (99999:ℝ)/100000 ≤ ‖mean (reciprocalFamily a ζ)‖) : False := by
  let q := reciprocalFamily a ζ
  let δ := 1-‖mean q‖
  have hunit (j) : ‖q j‖ ≤ 1 := (reciprocal_norm_lt_one a ζ hfar j).le
  have hs : secondMoment q < 1 := secondMoment_reciprocal_lt_one (by omega) _ _ hfar
  have hb := near_mean_variance_bounds (by omega : 0 < m) q hs hr
  have hδ : 0 < δ := hb.1
  have hδmax : δ ≤ 1/100000 := hb.2.1
  have hr1 : ‖mean q‖ < 1 := by change 0 < 1-‖mean q‖ at hδ; linarith
  have hrad := near_radial_distance (by omega : 0 < m) hm12 a ζ hcenter hfar hr
  have hc := near_complex_controls ha hr hr1 hrad
  have ha2 : a^2 ≤ 2 := hc.2.1.le
  have hau : a ≤ 1+2*δ := hc.1.2
  have har : a*‖mean q‖ ≤ 2 := by
    have hh := mul_le_mul_of_nonneg_left hr1.le ha
    linarith only [hh,hau,hδmax]
  have hμ : mean q ≠ 0 := by apply norm_ne_zero_iff.mp; change (99999:ℝ)/100000 ≤ ‖mean q‖ at hr; linarith
  have hphase : ‖meanPhase q-1‖ ≤ 5*δ := hc.2.2.1
  have hdμ : ‖(1:ℂ)-(a:ℂ)*mean q‖ ≤ 12*δ := hc.2.2.2
  have hQ := near_quadratic_lower hm hm12 q hμ hunit hδ.le hδmax rfl hphase hdμ
  have hT := near_tail_integral hm hm12 q ha ha2 har hb.2.2.2.2 hδ.le hδmax hdμ
  let u (k : Fin m) := z (i.succAbove k)
  have hC : ‖(a:ℂ)*mean q*jointProduct u q‖ ≤ ‖mean q‖ := by
    have hprod := Finset.prod_le_one (fun j (_ : j ∈ Finset.univ) => norm_nonneg (q j)) (fun j _ => hunit j)
    have hz := Fin.prod_univ_succAbove (fun j => ‖z j‖) i
    rw [hi] at hz
    calc
      _ = (∏ j, ‖z j‖)*‖mean q‖*(∏ j, ‖q j‖) := by simp only [jointProduct,norm_mul,norm_prod,hz,u]; ring
      _ ≤ 1*‖mean q‖*1 := mul_le_mul (mul_le_mul_of_nonneg_right hM (norm_nonneg _)) hprod
        (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
      _ = _ := by ring
  have htest := signed_integral_norm_test (by omega : 2 ≤ m) q ha (jointProduct u q)
    (physical_origin_identity z i hi hd ζ hζ) hC hdμ hQ
  have hp : (12*δ)^(m+1) ≤ (12*δ)^4 := pow_le_pow_of_le_one (by positivity) (by linarith) (by omega)
  have hquad := mul_le_mul_of_nonneg_right ha2 (sq_nonneg δ)
  have htail128 : 40*δ*Real.sqrt δ ≤ 128*δ*Real.sqrt δ := by
    nlinarith only [mul_nonneg hδ.le (Real.sqrt_nonneg δ)]
  apply near_final_impossible hδ hδmax
  have hδeq : δ = 1-‖mean q‖ := rfl
  nlinarith only [htest,hp,hquad,hT,htail128,hδeq]

/-- A genuine positive-width, certificate-free portion of the small-variance
clearance, in degrees four through thirteen. -/
theorem critical_near_mark_of_thin_radial_shell {m : ℕ} (hm : 3 ≤ m) (hm12 : m ≤ 12)
    (z : Fin (m+1) → ℂ) (i : Fin (m+1)) {a ε d : ℝ} (ha : 0 < a) (hi : z i = (a:ℂ))
    (hc : ∑ j, z j = 0) (hM : ‖(rootPoly z).eval 0‖ ≤ 1) (hε : 0 ≤ ε) (hd : 0 < d)
    (hr : ∀ j, ‖z j‖^2 ≤ ‖z i‖^2+ε) (hsep : ∀ j, j ≠ i → d ≤ dist (z i) (z j))
    (hthin : a*(99999/100000) ≤ 1-ε/d^2) :
    ∃ w, (rootPoly z).derivative.eval w = 0 ∧ dist (z i) w ≤ 1 := by
  classical
  by_contra! hf
  have hdeg : (rootPoly z).natDegree = m+1 := by simp [rootPoly]
  have hcard : (rootPoly z).derivative.roots.card = m := by
    rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots,natDegree_derivative,hdeg]; omega
  have he := multiset_fin_enumeration (rootPoly z).derivative.roots
  rw [hcard] at he
  obtain ⟨ζ,hζ⟩ := he
  have hcent := critical_root_sum_zero (rootPoly z) (by rw [hdeg]; omega) (by
    simpa only [rootPoly_roots_eq,Multiset.sum_coe,List.sum_ofFn] using hc)
  rw [← hζ] at hcent
  simp only [Multiset.sum_coe,List.sum_ofFn] at hcent
  have hfar (j : Fin m) : 1 < ‖(a:ℂ)-ζ j‖ := by
    have hw : ζ j ∈ (rootPoly z).derivative.roots := by rw [← hζ]; simp
    simpa only [dist_eq_norm,hi] using hf _ (Polynomial.isRoot_of_mem_roots hw)
  have hreg : (rootPoly z).derivative.eval (z i) ≠ 0 := by
    intro h; have hh := hf _ h; rw [dist_self] at hh; linarith
  have hM' : ∏ j, ‖z j‖ ≤ 1 := by simpa [rootPoly,eval_prod] using hM
  apply small_degree_near_uniform_impossible hm hm12 z i ha.le hi hreg ζ hζ hcent hfar hM'
  have h := near_circle_critical_projection z i hε hd hr hsep (fun w hw => (hf w hw).le)
  rw [← hζ] at h
  simp only [Nat.add_sub_cancel,Multiset.map_coe,List.map_ofFn,Multiset.sum_coe,List.sum_ofFn,Function.comp_def,hi] at h
  let q := reciprocalFamily a ζ
  have hsum : (∑ j, ((a:ℂ)/((a:ℂ)-ζ j)).re) = (m:ℝ)*((a:ℂ)*mean q).re := by
    simp only [div_eq_mul_inv]
    change (∑ j, ((a:ℂ)*q j).re) = _
    rw [← Complex.re_sum,← Finset.mul_sum,sum_eq_card_mul_mean (by omega)]
    rw [show (a:ℂ)*((m:ℂ)*mean q) = (m:ℂ)*((a:ℂ)*mean q) by ring]
    simp
  rw [hsum] at h
  have hmR : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have low := (mul_le_mul_iff_right₀ hmR).mp h
  have hn : ((a:ℂ)*mean q).re ≤ a*‖mean q‖ := by simpa [norm_mul,Real.norm_of_nonneg ha.le] using Complex.re_le_norm ((a:ℂ)*mean q)
  exact (mul_le_mul_iff_right₀ ha).mp (hthin.trans (low.trans hn))

/-- Uniform shell exclusion for arbitrary angular positions, including the
regular polygon limit. In degrees 4–13 the centered product bound and squared
radii within 10⁻⁹ of one suffice. -/
theorem critical_near_mark_of_uniform_shell {m : ℕ} (hm : 3 ≤ m) (hm12 : m ≤ 12)
    (z : Fin (m+1) → ℂ) (i : Fin (m+1)) {a : ℝ} (ha : 0 ≤ a) (hi : z i = (a:ℂ))
    (hc : ∑ j, z j = 0) (hM : ‖(rootPoly z).eval 0‖ ≤ 1)
    (hr : ∀ j, |‖z j‖^2-1| ≤ 1/1000000000) :
    ∃ w, (rootPoly z).derivative.eval w = 0 ∧ dist (z i) w ≤ 1 := by
  by_contra! hf
  have haNorm : ‖z i‖ = a := by simp [hi,Real.norm_of_nonneg ha]
  have hmark := abs_le.mp (hr i)
  rw [haNorm] at hmark
  have hapos : 0 < a := by by_contra! e; have := le_antisymm e ha; nlinarith [hmark.1]
  have hahi : a ≤ 1+1/1000000000 := by nlinarith [hmark.2,sq_nonneg (a-1)]
  let d := 1/(2*(m:ℝ))
  have hmR : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hmR12 : (m:ℝ) ≤ 12 := by exact_mod_cast hm12
  have hd : 0 < d := by dsimp [d]; positivity
  have hsep (j : Fin (m+1)) (hj : j ≠ i) : d ≤ dist (z i) (z j) := by
    have h := marked_pair_separation z i j hj (fun w hw => (hf w hw).le)
    apply (div_le_iff₀ (by positivity : 0 < 2*(m:ℝ))).mpr
    linarith only [h,Real.log_two_gt_d9]
  have hrad (j : Fin (m+1)) : ‖z j‖^2 ≤ ‖z i‖^2+2/1000000000 := by
    linarith only [(abs_le.mp (hr j)).2,(abs_le.mp (hr i)).1]
  have hratio : (2/1000000000:ℝ)/d^2 = 8*(m:ℝ)^2/1000000000 := by dsimp [d]; field_simp; ring
  have hthin : a*(99999/100000) ≤ 1-(2/1000000000)/d^2 := by
    rw [hratio]
    nlinarith only [hahi,pow_le_pow_left₀ hmR.le hmR12 2]
  obtain ⟨w,hw,hdist⟩ := critical_near_mark_of_thin_radial_shell hm hm12 z i hapos hi hc hM
    (by norm_num : 0 ≤ (2/1000000000:ℝ)) hd hrad hsep hthin
  exact (not_lt_of_ge hdist) (hf w hw)

end Borcea
