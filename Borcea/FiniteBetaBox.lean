import Borcea.FiniteExclusions

/-! Rational lower coefficients in the quadratic primitive tests. -/

namespace Borcea.FiniteExclusions
def Box.betaAA (b : Box) : ℚ := b.al^2*b.sl
def Box.betaH (b : Box) (V : ℚ) : ℚ :=
  max (b.rl^2+min ((1-V)*(1-b.sh)) ((1-V)*(1-b.sl))) (1-(b.ah^2+V)*(b.sh-b.rl^2))
end Borcea.FiniteExclusions

namespace Borcea.FiniteBeta
open BorceaVariance FiniteExclusions Polynomial

theorem critical_data {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) (i : Fin n)
    (a : ℝ) (hi : z i = (a:ℂ)) (hc : ∑ j,z j = 0)
    (hf : ∀ w,(rootPoly z).derivative.eval w = 0 → 1 ≤ dist (z i) w)
    (ζ : Fin (n-1) → ℂ) (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots)
    (U V : ℝ) (hU : (∑ j, ‖z j‖^2)/(n:ℝ) ≤ U) (hUV : ((n:ℝ)-2)/((n:ℝ)-1)*U ≤ V) :
    (∑ j, ζ j = 0) ∧ (∀ j, 1 ≤ ‖(a:ℂ)-ζ j‖) ∧ secondMoment ζ ≤ V := by
  have hdeg : (rootPoly z).natDegree = n := by simp [rootPoly]
  have roots := rootPoly_roots_eq z
  have hcent : (rootPoly z).roots.sum = 0 := by simpa only [roots, Multiset.sum_coe, List.sum_ofFn] using hc
  refine ⟨?_,?_,?_⟩
  · have h := critical_root_sum_zero (rootPoly z) (by simpa only [hdeg] using hn) hcent
    rw [← hζ] at h
    simpa only [Multiset.sum_coe, List.sum_ofFn] using h
  · intro j
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [← hζ]; simp
    simpa [hi,dist_eq_norm] using hf _ (isRoot_of_mem_roots hj)
  · have h := critical_quadratic_gap hn z hcent
    rw [roots, ← hζ] at h
    simp only [Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn, Function.comp_def] at h
    have hr : (n:ℝ)-1 = (↑(n-1):ℝ) := by rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
    have hm : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
    have hfrac : 0 ≤ ((n:ℝ)-2)/((n:ℝ)-1) :=
      div_nonneg (sub_nonneg.mpr (by exact_mod_cast hn)) hm.le
    conv_lhs at h => rw [hr, sum_sq_eq_card_mul_secondMoment (by omega) ζ, mul_div_cancel_left₀ _
      (show (↑(n-1):ℝ) ≠ 0 by exact_mod_cast (show n-1 ≠ 0 by omega))]
    refine h.trans ((le_of_eq ?_).trans ((mul_le_mul_of_nonneg_left hU hfrac).trans hUV))
    field_simp [hm.ne'] <;> ring

/-- Both native beta coefficients bound the corresponding terms at every
physical configuration in the given closed box. -/
theorem physical_beta_box {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) (i : Fin n)
    (a : ℝ) (ha : 0 ≤ a) (hi : z i = (a:ℂ)) (hc : ∑ j,z j = 0)
    (hf : ∀ w,(rootPoly z).derivative.eval w = 0 → 1 ≤ dist (z i) w)
    (ζ : Fin (n-1) → ℂ) (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots)
    (U : ℝ) (V : ℚ) (hU : (∑ j, ‖z j‖^2)/(n:ℝ) ≤ U)
    (hUV : ((n:ℝ)-2)/((n:ℝ)-1)*U ≤ (V:ℝ))
    (b : Box) (hdom : 0 ≤ b.al ∧ 0 ≤ b.rl ∧ 0 ≤ b.sl)
    (hb : b.Contains a ‖mean (reciprocalFamily a ζ)‖ (secondMoment (reciprocalFamily a ζ))) :
    let q := reciprocalFamily a ζ
    (b.betaH V:ℝ) ≤ 2*a*(mean q).re-a^2*secondMoment q ∧ (b.betaAA:ℝ) ≤ a^2*secondMoment q := by
  let q := reciprocalFamily a ζ
  obtain ⟨hcent,hfar,hV⟩ := critical_data hn z i a hi hc hf ζ hζ U V hU hUV
  have hm : 0 < n-1 := by omega
  have feas := feasible_of_critical_family hm a ha ζ hcent hfar hV
  have hrad := reciprocal_weighted_cauchy_closed hm a ζ hcent hfar
  change ‖mean q-((a*secondMoment q:ℝ):ℂ)‖^2 ≤ _ at hrad
  rw [norm_sub_real_sq] at hrad
  change _ ≤ (secondMoment ζ-beta a (mean q) (secondMoment q) 1)*(1-secondMoment q) at hrad
  simp only [beta,one_pow,mul_one] at hrad
  have h1 : ‖mean q‖^2+(1-(V:ℝ))*(1-secondMoment q) ≤ 2*a*(mean q).re-a^2*secondMoment q := by
    have mono := mul_le_mul_of_nonneg_right hV (sub_nonneg.mpr feas.second_le_one)
    change secondMoment ζ*(1-secondMoment q) ≤ (V:ℝ)*(1-secondMoment q) at mono
    nlinarith only [hrad,mono]
  have h2 := reciprocal_moment_endpoint hm a ζ hcent
    (fun j => norm_pos_iff.mp (zero_lt_one.trans_le (hfar j))) hV
  change beta a (mean q) (secondMoment q) 1 ≤ (a^2+(V:ℝ))*centeredVariance q at h2
  simp only [beta,one_pow,mul_one,centeredVariance] at h2
  obtain ⟨hal,hah,hrl,_,hsl,hsh⟩ := hb
  have hal' : 0 ≤ (b.al:ℝ) := by exact_mod_cast hdom.1
  have hrl' : 0 ≤ (b.rl:ℝ) := by exact_mod_cast hdom.2.1
  have hsl' : 0 ≤ (b.sl:ℝ) := by exact_mod_cast hdom.2.2
  have hr := pow_le_pow_left₀ hrl' hrl 2
  have hV0 := (QuadraticTangZhang.secondMoment_nonneg ζ).trans hV
  have hd : 0 ≤ secondMoment q-‖mean q‖^2 := sub_nonneg.mpr feas.mean_square
  have hex := mul_le_mul (add_le_add_left (pow_le_pow_left₀ ha hah 2) (V:ℝ))
    (sub_le_sub hsh hr) hd (add_nonneg (sq_nonneg (b.ah:ℝ)) hV0)
  have hmin : min ((1-(V:ℝ))*(1-(b.sh:ℝ))) ((1-(V:ℝ))*(1-(b.sl:ℝ))) ≤
      (1-(V:ℝ))*(1-secondMoment q) := by
    rcases le_total (0:ℝ) (1-V) with hp | hm
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hsh 1) hp)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left (sub_le_sub_left hsl 1) hm)
  dsimp only
  simp only [Box.betaH,Box.betaAA,Rat.cast_max,Rat.cast_min,Rat.cast_mul,Rat.cast_add,
    Rat.cast_sub,Rat.cast_pow,Rat.cast_one,max_le_iff]
  exact ⟨⟨(add_le_add hr hmin).trans h1,by linarith only [h2,hex]⟩,
    mul_le_mul (pow_le_pow_left₀ hal' hal 2) hsl hsl' (sq_nonneg a)⟩

end Borcea.FiniteBeta

