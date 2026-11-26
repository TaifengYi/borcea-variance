import Borcea.PairDisk
import Borcea.CriticalBudget
import Borcea.LargeDegree
import BorceaVariance.ReciprocalMoments

/-! Necessary conditions in the `simple.cpp` finite register. The
reciprocal Cauchy identities are based on Teng Zhang's `BorceaVariance`;
the nearest-distance normalization here includes critical points exactly at
unit distance. -/

namespace Borcea.FiniteExclusions

open BorceaVariance Polynomial
open scoped ComplexConjugate

/-- Integer-power form of the norm-comparison cap on the ordinary quadratic moment. -/
theorem variance_power_cap {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ)
    (hc : ∑ j, z j = 0) (hp : variance (33/20) z < 1) :
    ((∑ j, ‖z j‖^2) / (n:ℝ))^33 ≤ (n:ℝ)^7 := by
  let U := (∑ j, ‖z j‖^2) / (n:ℝ)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hB (j : Fin n) : ‖z j‖ ≤ Real.sqrt ((n:ℝ)*U) := by
    have hl : ‖z j‖^2 ≤ ∑ j, ‖z j‖^2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg ‖z i‖) (Finset.mem_univ j)
    rw [← Real.sqrt_sq (norm_nonneg (z j))]
    apply Real.sqrt_le_sqrt
    calc
      _ ≤ ∑ j, ‖z j‖^2 := hl
      _ = (n:ℝ)*U := by dsimp [U]; field_simp
  have hf := far_radius_33_20 hn z hc hp hB
  change U^20 ≤ _ at hf
  have hsq := pow_le_pow_left₀ (pow_nonneg hU 20) hf 2
  rw [← pow_mul U, ← pow_mul (Real.sqrt _), show 7 * 2 = 2 * 7 by decide,
    pow_mul (Real.sqrt _), Real.sq_sqrt (by positivity), mul_pow] at hsq
  change U^33 ≤ (n:ℝ)^7
  rcases hU.eq_or_lt with heq | hu'
  · rw [← heq, zero_pow (by decide : (33:ℕ) ≠ 0)]
    exact pow_nonneg hn'.le 7
  have h40 : 20 * 2 = 33 + 7 := by decide
  rw [h40, pow_add] at hsq
  exact (mul_le_mul_iff_left₀ (pow_pos hu' 7)).mp hsq

/-- A coarse second-moment bound throughout the finite register. -/
theorem variance_cap_three {n : ℕ} (hn : 0 < n) (hN : n ≤ 159) (z : Fin n → ℂ)
    (hc : ∑ j, z j = 0) (hp : variance (33/20) z < 1) :
    (∑ j, ‖z j‖^2) / (n:ℝ) ≤ 3 := by
  have h33 := variance_power_cap hn z hc hp
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  by_contra! hu
  have h159 := pow_le_pow_left₀ hn'.le (show (n:ℝ) ≤ 159 by exact_mod_cast hN) 7
  have h3 := pow_lt_pow_left₀ hu (by norm_num : 0 ≤ (3:ℝ)) (by decide : (33:ℕ) ≠ 0)
  norm_num at h159 h3
  linarith

theorem reciprocal_weighted_cauchy_closed {m : ℕ} (hm : 0 < m)
    (a : ℝ) (ζ : Fin m → ℂ) (hc : ∑ j, ζ j = 0)
    (hf : ∀ j, 1 ≤ ‖(a:ℂ)-ζ j‖) :
    let q := reciprocalFamily a ζ
    ‖mean q-((a*secondMoment q:ℝ):ℂ)‖^2 ≤
      (secondMoment ζ-beta a (mean q) (secondMoment q) 1)*(1-secondMoment q) := by
  have hne (j : Fin m) : (a:ℂ)-ζ j ≠ 0 :=
    norm_pos_iff.mp (zero_lt_one.trans_le (hf j))
  have hw (j : Fin m) : 0 ≤ 1-‖reciprocalFamily a ζ j‖^2 := by
    have hq : ‖reciprocalFamily a ζ j‖ ≤ 1 := by
      rw [reciprocalFamily, norm_inv]
      exact inv_le_one_of_one_le₀ (hf j)
    nlinarith [norm_nonneg (reciprocalFamily a ζ j)]
  have hcs := weighted_complex_cauchy Finset.univ
    (fun j => 1-‖reciprocalFamily a ζ j‖^2) (fun j => conj (ζ j))
    (fun _ => 1) (fun j _ => hw j)
  simp only [mul_one, norm_one, one_pow] at hcs
  rw [reciprocal_weighted_identity hm a ζ hc hne,
    reciprocal_weighted_energy hm a ζ hne, reciprocal_weight_sum hm a ζ] at hcs
  simp only [norm_mul, Complex.norm_natCast] at hcs
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hp)).mp
  convert hcs using 1 <;> first | rfl | ring

/-- Algebraic inequalities on actual reciprocal coordinates. The auxiliary
upper bound V controls the average squared modulus of the critical points. -/
structure Feasible (a r s V : ℝ) : Prop where
  radius_nonneg : 0 ≤ a
  mean_nonneg : 0 ≤ r
  mean_square : r^2 ≤ s
  second_le_one : s ≤ 1
  inverse : 1 ≤ s*(a^2+V)
  displacement : (a-r)^2 ≤ (a^2+V-1)*(1-s)
  covariance : (1-a*r)^2 ≤ V*(s-r^2)

theorem feasible_of_critical_family {m : ℕ} (hm : 0 < m) (a : ℝ) (ha : 0 ≤ a)
    (ζ : Fin m → ℂ) (hc : ∑ j, ζ j = 0) (hf : ∀ j, 1 ≤ ‖(a:ℂ)-ζ j‖)
    {V : ℝ} (hV : secondMoment ζ ≤ V) :
    Feasible a ‖mean (reciprocalFamily a ζ)‖ (secondMoment (reciprocalFamily a ζ)) V := by
  let q := reciprocalFamily a ζ
  have hne (j : Fin m) : (a:ℂ)-ζ j ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (hf j))
  have hs : secondMoment q ≤ 1 := by
    have he := sum_sq_eq_card_mul_secondMoment hm q
    have hq (j : Fin m) : ‖q j‖ ≤ 1 := by
      rw [show q j = ((a:ℂ)-ζ j)⁻¹ from rfl, norm_inv]
      exact inv_le_one_of_one_le₀ (hf j)
    have hle := Finset.sum_le_sum (s := Finset.univ)
      (f := fun j => ‖q j‖^2) (g := fun _ => (1:ℝ)) (fun j _ => by
        nlinarith [hq j, norm_nonneg (q j)])
    rw [he] at hle
    exact (mul_le_mul_iff_right₀ (show 0 < (m:ℝ) by exact_mod_cast hm)).mp
      (by simpa using hle)
  have hdist := reciprocal_weighted_cauchy_closed hm a ζ hc hf
  change ‖mean q - ((a*secondMoment q:ℝ):ℂ)‖^2 ≤ _ at hdist
  have hmono := mul_le_mul_of_nonneg_right hV (sub_nonneg.mpr hs)
  rw [norm_sub_real_sq] at hdist
  change _ ≤ (secondMoment ζ-beta a (mean q) (secondMoment q) 1)*(1-secondMoment q) at hdist
  simp only [beta, one_pow, mul_one] at hdist
  have hd : ‖mean q-(a:ℂ)‖^2 ≤ (a^2+V-1)*(1-secondMoment q) := by
    rw [norm_sub_real_sq]
    nlinarith
  have dr := abs_norm_sub_norm_le (mean q) (a:ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha] at dr
  have dr2 := pow_le_pow_left₀ (abs_nonneg _) dr 2
  rw [sq_abs] at dr2
  have cv := reciprocal_moment_B hm a ζ hc hne hV
  have cr := abs_norm_sub_norm_le (1:ℂ) ((a:ℂ)*mean q)
  simp only [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha] at cr
  have cr2 := pow_le_pow_left₀ (abs_nonneg _) cr 2
  rw [sq_abs] at cr2
  exact ⟨ha, norm_nonneg _, sub_nonneg.mp (centeredVariance_nonneg hm q), hs,
    reciprocal_inverse_moment hm a ζ hc hne hV, by nlinarith, cr2.trans cv⟩

/-- Every normalized tuple in the finite register supplies a feasible point
with the actual multiset of critical points and hence with its multiplicities. -/
theorem physical_feasibility_of_cap {n : ℕ} (hn : 2 ≤ n)
    (z : Fin n → ℂ) (i : Fin n) (a : ℝ) (ha : 0 ≤ a) (hi : z i = (a:ℂ))
    (hc : ∑ j, z j = 0) (U V : ℝ) (hU : (∑ j, ‖z j‖^2)/(n:ℝ) ≤ U)
    (hUV : ((n:ℝ)-2)/((n:ℝ)-1)*U ≤ V)
    (hf : ∀ w, (rootPoly z).derivative.eval w = 0 → 1 ≤ dist (z i) w) :
    ∃ ζ : Fin (n-1) → ℂ, ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots ∧
      Feasible a ‖mean (reciprocalFamily a ζ)‖ (secondMoment (reciprocalFamily a ζ)) V := by
  have hdeg : (rootPoly z).natDegree = n := by simp [rootPoly]
  have roots := Borcea.rootPoly_roots_eq z
  have hcent : (rootPoly z).roots.sum = 0 := by simpa only [roots, Multiset.sum_coe, List.sum_ofFn]
  have hcard : (rootPoly z).derivative.roots.card = n-1 := by
    rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, Polynomial.natDegree_derivative, hdeg]
  have he := multiset_fin_enumeration (rootPoly z).derivative.roots
  rw [hcard] at he
  obtain ⟨ζ,hζ⟩ := he
  refine ⟨ζ,hζ,feasible_of_critical_family (by omega) a ha ζ ?_ ?_ ?_⟩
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

theorem physical_feasibility {n : ℕ} (hn : 2 ≤ n) (hN : n ≤ 159)
    (z : Fin n → ℂ) (i : Fin n) (a : ℝ) (ha : 0 ≤ a) (hi : z i = (a:ℂ))
    (hc : ∑ j, z j = 0) (hp : variance (33/20) z < 1)
    (hf : ∀ w, (rootPoly z).derivative.eval w = 0 → 1 ≤ dist (z i) w) :
    ∃ ζ : Fin (n-1) → ℂ, ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots ∧
      Feasible a ‖mean (reciprocalFamily a ζ)‖ (secondMoment (reciprocalFamily a ζ)) 3 := by
  apply physical_feasibility_of_cap hn z i a ha hi hc 3 3 (variance_cap_three (by omega) hN z hc hp) _ hf
  have hm : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  have hle : ((n:ℝ)-2)/((n:ℝ)-1) ≤ 1 := (div_le_one hm).mpr (by linarith)
  linarith

/-- Closed rational boxes in the native variables a, r and s. These tests
do not restrict the fourth variable, the ordinary root product M. -/
structure Box where
  al : ℚ
  ah : ℚ
  rl : ℚ
  rh : ℚ
  sl : ℚ
  sh : ℚ
  deriving DecidableEq

def Box.Contains (b : Box) (a r s : ℝ) : Prop :=
  (b.al:ℝ) ≤ a ∧ a ≤ b.ah ∧ (b.rl:ℝ) ≤ r ∧ r ≤ b.rh ∧ (b.sl:ℝ) ≤ s ∧ s ≤ b.sh

private def distanceGap (b : Box) : ℚ := max 0 (max (b.al-b.rh) (b.rl-b.ah))
private def productGap (b : Box) : ℚ := max 0 (max (1-b.ah*b.rh) (b.al*b.rl-1))

/-- Exact versions of four native rejection tests, at a nonnegative upper bound V
on the critical quadratic mean. -/
def Box.rejects (b : Box) (V : ℚ) : Bool := decide
  (0 ≤ b.al ∧ 0 ≤ b.rl ∧ 0 ≤ V ∧
    (b.sh < b.rl^2 ∨ b.sh*(b.ah^2+V) < 1 ∨
     (b.ah^2+V-1)*(1-b.sl) < (distanceGap b)^2 ∨
     V*(b.sh-b.rl^2) < (productGap b)^2))

theorem box_sound {a r s : ℝ} {V : ℚ} (h : Feasible a r s V) {b : Box}
    (hc : b.Contains a r s) : b.rejects V = false := by
  obtain ⟨hal,hah,hrl,hrh,hsl,hsh⟩ := hc
  unfold Box.rejects
  rw [decide_eq_false_iff_not]
  rintro ⟨hal0,hrl0,hV,tests⟩
  have hal' : 0 ≤ (b.al:ℝ) := by exact_mod_cast hal0
  have hrl' : 0 ≤ (b.rl:ℝ) := by exact_mod_cast hrl0
  have hV' : (0:ℝ) ≤ V := by exact_mod_cast hV
  have hrlo := pow_le_pow_left₀ hrl' hrl 2
  have hahi := pow_le_pow_left₀ h.radius_nonneg hah 2
  have hden : 1 ≤ a^2+(V:ℝ) := h.inverse.trans
    (by simpa using mul_le_mul_of_nonneg_right h.second_le_one (add_nonneg (sq_nonneg a) hV'))
  have hs0 := (sq_nonneg r).trans h.mean_square
  have dgap : (distanceGap b : ℝ) ≤ |a-r| := by
    simp only [distanceGap, Rat.cast_max, Rat.cast_zero, Rat.cast_sub, max_le_iff]
    exact ⟨abs_nonneg _, (by linarith : (b.al:ℝ)-b.rh ≤ a-r) |>.trans (le_abs_self _),
      (by linarith : (b.rl:ℝ)-b.ah ≤ -(a-r)) |>.trans (neg_le_abs _)⟩
  have prodlo := mul_le_mul hal hrl hrl' h.radius_nonneg
  have prodhi := mul_le_mul hah hrh h.mean_nonneg (h.radius_nonneg.trans hah)
  have pgap : (productGap b : ℝ) ≤ |1-a*r| := by
    simp only [productGap, Rat.cast_max, Rat.cast_zero, Rat.cast_one, Rat.cast_sub, Rat.cast_mul,
      max_le_iff]
    exact ⟨abs_nonneg _, (by linarith : 1-(b.ah:ℝ)*b.rh ≤ 1-a*r) |>.trans (le_abs_self _),
      (by linarith : (b.al:ℝ)*b.rl-1 ≤ -(1-a*r)) |>.trans (neg_le_abs _)⟩
  have dg0 : (0:ℝ) ≤ distanceGap b := by simp [distanceGap]
  have pg0 : (0:ℝ) ≤ productGap b := by simp [productGap]
  rcases tests with ht | ht | ht | ht
  · exact (not_lt_of_ge (hrlo.trans (h.mean_square.trans hsh))) (by exact_mod_cast ht)
  · have hb := mul_le_mul hsh (by linarith : a^2+(V:ℝ) ≤ (b.ah:ℝ)^2+V)
      (by linarith [sq_nonneg a] : 0 ≤ a^2+V) (hs0.trans hsh)
    exact (not_lt_of_ge (h.inverse.trans hb)) (by exact_mod_cast ht)
  · have hl := pow_le_pow_left₀ dg0 dgap 2
    rw [sq_abs] at hl
    have hb := mul_le_mul (by linarith : a^2+(V:ℝ)-1 ≤ (b.ah:ℝ)^2+V-1)
      (by linarith : 1-s ≤ 1-(b.sl:ℝ)) (sub_nonneg.mpr h.second_le_one)
      (by linarith)
    exact (not_lt_of_ge (hl.trans (h.displacement.trans hb))) (by exact_mod_cast ht)
  · have hl := pow_le_pow_left₀ pg0 pgap 2
    rw [sq_abs] at hl
    have hb := mul_le_mul_of_nonneg_left (sub_le_sub hsh hrlo) hV'
    exact (not_lt_of_ge (hl.trans (h.covariance.trans hb))) (by exact_mod_cast ht)

/-- A dyadic partition of the native inner domain. Each tile is a cylinder
over the whole M interval. -/
def tile (i j k : Fin 8) : Box :=
  ⟨5*(i.val:ℚ)/8, 5*((i.val:ℚ)+1)/8, (j.val:ℚ)/8, ((j.val:ℚ)+1)/8,
    (k.val:ℚ)/8, ((k.val:ℚ)+1)/8⟩

private theorem unit_grid {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    ∃ j : Fin 8, (j.val:ℝ)/8 ≤ x ∧ x ≤ ((j.val:ℝ)+1)/8 := by
  by_cases h : x = 1
  · exact ⟨7, by subst x; norm_num⟩
  have h8 : ⌊8*x⌋₊ < 8 := (Nat.floor_lt (by positivity)).mpr (by
    norm_num
    exact lt_of_le_of_ne hx' h)
  refine ⟨⟨⌊8*x⌋₊,h8⟩,?_,?_⟩
  · linarith [Nat.floor_le (show 0 ≤ 8*x by positivity)]
  · linarith [Nat.lt_floor_add_one (8*x)]

theorem tile_cover {a r s : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 5)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ∃ (i j k : Fin 8), (tile i j k).Contains a r s := by
  obtain ⟨i,hi,hi'⟩ := unit_grid (x := a/5) (by positivity) (by linarith)
  obtain ⟨j,hj,hj'⟩ := unit_grid hr hr'
  obtain ⟨k,hk,hk'⟩ := unit_grid hs hs'
  refine ⟨i,j,k,?_⟩
  unfold Box.Contains tile
  push_cast
  exact ⟨by linarith,by linarith,hj,hj',hk,hk'⟩

/-- Counting exact rational exclusions on this partition uses ordinary Lean
kernel reduction. Every rejection has the continuum interpretation in
`box_sound`. -/
theorem rejected_tile_count :
    (∑ i : Fin 8, ∑ j : Fin 8, ∑ k : Fin 8,
        if (tile i j k).rejects 3 then 1 else 0 : ℕ) = 268 := by
  decide +kernel

end Borcea.FiniteExclusions
