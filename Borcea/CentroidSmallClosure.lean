import Borcea.SmallMark
import Borcea.DirectPrimitive
import Borcea.SharpCritical

namespace Borcea
open BorceaVariance

/-- With mean ordinary radius at most one the full ordinary product is
bounded by three times the marked radius. -/
theorem small_root_product {m : ℕ} (hm : 0 < m) (z : Fin (m+1) → ℂ)
    (i : Fin (m+1)) (ht : (∑ j, ‖z j‖) ≤ (m:ℝ)+1) :
    (∏ j, ‖z j‖) ≤ 3*‖z i‖ := by
  let S := Finset.univ.erase i
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have hc : S.card = m := by simp [S]
  have hsum := Finset.sum_erase_add Finset.univ (fun j => ‖z j‖) (Finset.mem_univ i)
  have hs : (∑ j ∈ S, ‖z j‖)/(m:ℝ) ≤ 1+1/m := by
    rw [div_le_iff₀ hp,add_mul,one_mul,div_mul_cancel₀ _ hp.ne']
    change (∑ j ∈ Finset.univ.erase i, ‖z j‖) ≤ _
    linarith [norm_nonneg (z i)]
  have he := prod_le_mean_pow S (fun j => ‖z j‖) (by omega) (fun _ _ => norm_nonneg _)
  rw [hc] at he
  have hh := he.trans (pow_le_pow_left₀ (by positivity)
    (hs.trans (show 1+1/(m:ℝ) ≤ Real.exp (1/m) by linarith [Real.add_one_le_exp (1/(m:ℝ))])) m)
  rw [← Real.exp_nat_mul,mul_one_div_cancel hp.ne'] at hh
  rw [← Finset.mul_prod_erase Finset.univ (fun j => ‖z j‖) (Finset.mem_univ i)]
  rw [mul_comm 3]
  exact mul_le_mul_of_nonneg_left (hh.trans Real.exp_one_lt_three.le) (norm_nonneg _)

/-- The centroid-based direct primitive excludes the entire small marked-radius
range at logarithmic degree at least 40, given the physical gap estimate. -/
theorem centroid_small_exclusion {m : ℕ} (hm : 2 ≤ m) (hlog : 40 ≤ Real.log ((m:ℝ)+1))
    (z : Fin (m+1) → ℂ) (i : Fin (m+1)) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/8)
    (hi : z i = (a:ℂ)) (c : ℂ) (hc : ∑ j, z j = 0)
    (hcost : ∑ j, ‖z j-c‖^(33/20:ℝ) ≤ (m+1:ℕ))
    (hf : ∀ w, (rootPoly z).derivative.eval w = 0 → 1 ≤ dist (z i) w)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots)
    (hgap : a^2*secondMoment (reciprocalFamily a ζ) ≤
      (4*a+2)*(1-factorMean (reciprocalFamily a ζ) a 1)) : False := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let κ := factorMean q a 1
  let g := 1-κ
  let γ := g-κ/((m:ℝ)-1)
  have hmpos : 0 < (m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have hms : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1<m by omega))
  have hfar (j : Fin m) : 1 ≤ ‖(a:ℂ)-ζ j‖ := by
    have hmem : ζ j ∈ (rootPoly z).derivative.roots := by rw [← hζ]; simp [List.mem_ofFn]
    simpa only [hi,dist_eq_norm] using hf _ (Polynomial.isRoot_of_mem_roots hmem)
  have hq (j : Fin m) : ‖q j‖ ≤ 1 := (norm_inv _).trans_le (inv_le_one_of_one_le₀ (hfar j))
  have hs0 : 0 ≤ s := QuadraticTangZhang.secondMoment_nonneg q
  have hs : s ≤ 1 := by
    have hh := sum_sq_eq_card_mul_secondMoment (by omega : 0<m) q
    have he := Finset.sum_le_sum (s:=Finset.univ) (fun j (_ : j ∈ Finset.univ) =>
      pow_le_pow_left₀ (norm_nonneg _) (hq j) 2)
    simp only [hh,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at he
    exact (mul_le_mul_iff_right₀ hmpos).mp (by simpa only [mul_one] using he)
  have hk := factor_mean_le_reciprocal_power (by omega : 2≤m+1) z c hc hcost a ζ hζ hfar
  have ht := rpow_one_add_le_one_add_mul_self (s:=s-1) (by linarith)
    (by norm_num : (0:ℝ) ≤ 6/19) (by norm_num)
  rw [add_sub_cancel] at ht
  have hsg : (6/19)*(1-s) ≤ g := by
    change κ ≤ s^(6/19:ℝ) at hk
    dsimp only [g]; linarith
  have hg0 : 0 ≤ g := by linarith
  have hk0 : 0 ≤ κ := factorMean_nonneg q a 1
  have hg1 : g ≤ 1 := by dsimp [g]; linarith
  have has : a^2 ≤ (1/8:ℝ)^2 := pow_le_pow_left₀ ha ha' 2
  change a^2*s ≤ (4*a+2)*g at hgap
  have hbs : a^2*s ≤ (5/2)*g := hgap.trans (mul_le_mul_of_nonneg_right (by linarith) hg0)
  have hag : a^2 ≤ (8/3)*g := by
    by_cases hl : 19/20 ≤ s
    · nlinarith only [hbs,mul_le_mul_of_nonneg_left hl (sq_nonneg a),hg0]
    · linarith
  have hmark := FiniteExclusions.small_mark_necessary (by omega : 2≤m+1) z i a ha
    (by linarith) hi c hc hcost hf
  push_cast at hmark
  have hmg : 7 ≤ (m:ℝ)*g := by
    nlinarith only [hmark,hlog,ha,has,mul_le_mul_of_nonneg_left hag hmpos.le]
  have hgp : 0 < g := pos_of_mul_pos_right (by linarith : 0 < (m:ℝ)*g) hmpos.le
  have hk1 : κ ≤ 1 := by dsimp [g] at hg0; linarith
  have hγ : 4/5*g ≤ γ := by
    have he : κ/((m:ℝ)-1) ≤ g/5 := (div_le_iff₀ hms).mpr (by linarith only [hk1,hmg,hg1])
    dsimp only [γ]; linarith
  have hγp : 0 < γ := (mul_pos (by norm_num) hgp).trans_le hγ
  have hfirst := FiniteExclusions.centered_firstMoment_le (by omega : 0<m+1) z c hc hcost
  push_cast at hfirst
  have hprod : (∏ j, ‖z j‖) ≤ 3/8 := by
    have he := small_root_product (by omega) z i hfirst
    rw [hi,Complex.norm_real,Real.norm_of_nonneg ha] at he
    linarith
  have hreg : (rootPoly z).derivative.eval (z i) ≠ 0 := by
    intro hh; have he := hf _ hh; rw [dist_self] at he; linarith
  have htest := direct_linear_physical_test hm z i hi hreg ζ hζ
    (le_refl κ) hγp hprod
  change 1 ≤ κ^m+(m:ℝ)/((m:ℝ)+1)*(3/8*‖mean q‖*(Real.sqrt s)^m)+a^2*s/(γ^2*((m:ℝ)+1)) at htest
  have hpow : κ^m ≤ 1/32 := by
    have he : κ ≤ Real.exp (-g) := by dsimp only [g]; linarith [Real.add_one_le_exp (-(1-κ))]
    have hh := pow_le_pow_left₀ hk0 he m
    rw [← Real.exp_nat_mul,mul_neg,Real.exp_neg] at hh
    apply hh.trans
    rw [inv_eq_one_div,div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    have hl := Real.exp_le_exp.mpr (show 5 ≤ (m:ℝ)*g by linarith)
    rw [show (5:ℝ)=(5:ℕ)*1 by norm_num,Real.exp_nat_mul] at hl
    have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (by linarith [Real.add_one_le_exp (1:ℝ)] : 2 ≤ Real.exp 1) 5
    linarith
  have hmid : (m:ℝ)/((m:ℝ)+1)*(3/8*‖mean q‖*(Real.sqrt s)^m) ≤ 3/8 := by
    have hμ := QuadraticTangZhang.norm_meanComplex_le_one (by omega) q hs
    have h₁ := mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 3/8) hμ
    have h₂ := mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ 3/8*‖mean q‖)
      (pow_le_one₀ (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hs) (n:=m))
    exact (mul_le_of_le_one_left (by positivity)
      ((div_le_one (by positivity)).mpr (by linarith))).trans (h₂.trans h₁)
  have hrem : a^2*s/(γ^2*((m:ℝ)+1)) ≤ 9/16 := by
    rw [div_le_iff₀ (by positivity)]
    have hsγ := pow_le_pow_left₀ (mul_nonneg (by norm_num) hg0) hγ 2
    nlinarith only [hbs,mul_le_mul_of_nonneg_right hsγ hmpos.le,
      mul_le_mul_of_nonneg_right hmg hg0,sq_nonneg γ,hg0]
  linarith

end Borcea
