import Borcea.Counterexample
import Borcea.CriticalMass
import Borcea.FiniteScalar
import Borcea.Minimizer

namespace Borcea

/-- Normalized data forced by a strict endpoint violation in the large-degree
proof. The reciprocal sum counts every zero of the derivative with multiplicity. -/
structure EndpointViolation {n : ℕ} (z : Fin n → ℂ) (i : Fin n) (a : ℝ) : Prop where
  radius_pos : 0 < a
  mark_eq : z i = (a : ℂ)
  total : (∑ j, ‖z j‖) = n
  median : ∀ d : ℂ, (∑ j, ‖z j‖) ≤ ∑ j, dist (z j) d
  outside : ∀ w, (rootPoly z).derivative.eval w = 0 → 1 < dist (z i) w
  simple : (rootPoly z).derivative.eval (z i) ≠ 0
  scalar : 7 < ((n : ℝ)-1)*a^2
  mass : 7 < a^2 * ((rootPoly z).derivative.roots.map (fun w => ((dist (z i) w)^2)⁻¹)).sum
  floor : 1/(1+a)^2 ≤ ((rootPoly z).derivative.roots.map (fun w => ((dist (z i) w)^2)⁻¹)).sum
      / ((n-1 : ℕ) : ℝ)

/-- The three finite-degree scalar joins in the high-degree register. -/
theorem EndpointViolation.radius_gt_scalar_cut {n : ℕ} (hn : 149 ≤ n) (hN : n ≤ 169)
    {z : Fin n → ℂ} {i : Fin n} {a : ℝ} (v : EndpointViolation z i a) :
    (if n = 149 then 237/1000 else if n ≤ 159 then 231/1000 else 216/1000) < a := by
  by_contra! ha
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hc0 : ∀ d : ℂ, (∑ j, dist (z j) 0) ≤ ∑ j, dist (z j) d := by
    simpa only [dist_zero_right] using v.median
  have ha' : dist (z i) 0 = a := by
    rw [v.mark_eq,dist_zero_right,Complex.norm_real,Real.norm_of_nonneg v.radius_pos.le]
  have hmean : (∑ j, dist (z j) 0)/(n : ℝ) = 1 := by
    simp only [dist_zero_right,v.total,div_self hn']
  have h : MarkedBound 1 z i := by
    by_cases he : n = 149
    · subst n
      norm_num only [Nat.cast_ofNat] at hmean
      apply degree149_scalar_markedBound z i 0 hc0 _ le_rfl
      rw [ha',hmean,mul_one]
      simpa using ha
    · apply degrees150_169_scalar_markedBound (by omega) hN z i 0 hc0 _ le_rfl
      rw [ha',hmean,mul_one]
      simpa only [he,ite_false] using ha
  obtain ⟨w,hw,hd⟩ := h 0
  simp only [Real.rpow_one,hmean] at hd
  exact (v.outside w hw).not_ge hd

/-- A violation at any exponent in the requested interval supplies normalized
geometric-median data for the endpoint checker at that same degree and mark. -/
theorem normalize_endpoint_violation {n : ℕ} (hn : 149 ≤ n) {p : ℝ} (hp : 1 ≤ p)
    (z : Fin n → ℂ) (i : Fin n) (hfail : ¬ MarkedBound p z i) :
    ∃ (y : Fin n → ℂ) (a : ℝ), EndpointViolation y i a := by
  classical
  have hbad : ¬ MarkedBound 1 z i := fun h => hfail (h.mono (by norm_num) hp)
  obtain ⟨c,cm,_⟩ := exists_variance_center (by omega : 0 < n) z (by norm_num : (0 : ℝ) < 1)
  simp only [Real.rpow_one] at cm
  let r := (∑ j, dist (z j) c)/(n : ℝ)
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hrs : (∑ j, dist (z j) c) = (n : ℝ)*r := by dsimp [r]; field_simp
  have hp' : 0 < r := by
    have hnn : 0 ≤ r := by dsimp [r]; positivity
    by_contra! hr
    have hzero := le_antisymm hr hnn
    have hd := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) =>
      dist_nonneg (x:=z j) (y:=c)) (Finset.mem_univ i)
    rw [hrs, hzero, mul_zero] at hd
    have hmark0 := le_antisymm hd dist_nonneg
    exact hbad (markedBound_of_near_median hn z i c cm (by rw [hmark0, mul_zero]; positivity))
  have hfail1 := hbad
  unfold MarkedBound at hfail1
  push Not at hfail1
  obtain ⟨d,hd⟩ := hfail1
  have horig (w : ℂ) (hw : (rootPoly z).derivative.eval w = 0) : r < dist (z i) w := by
    apply (div_le_div_of_nonneg_right (cm d) hnpos.le).trans_lt
    simpa only [Real.rpow_one] using hd w hw
  obtain ⟨y,k,hk,hy,hmark,ht,hm,hscale⟩ := normalize_at_mark_affine z i c hp' hrs cm
  let a := dist (z i) c/r
  have ha : 0 ≤ a := div_nonneg dist_nonneg hp'.le
  have hcrit (ξ : ℂ) (hξ : (rootPoly y).derivative.eval ξ = 0) : 1 < dist (y i) ξ := by
    let w := ξ/k+c
    have hw : k*(w-c) = ξ := by simp [w, hk, mul_comm k]
    have hid := derivative_eval_affine z k c w
    rw [← hy, hw, hξ] at hid
    have hroot := (mul_eq_zero.mp hid.symm).resolve_left (pow_ne_zero _ hk)
    rw [hy, ← hw, hscale (z i) w, lt_div_iff₀ hp', one_mul]
    exact horig w hroot
  have hreg : (rootPoly y).derivative.eval (y i) ≠ 0 := by
    intro he
    have hb := hcrit _ he; rw [dist_self] at hb; linarith
  have hscalar : 7 < ((n : ℝ)-1)*a^2 := by
    by_contra! hsmall
    have hpr := largeDegree_scalar_product hn y i ha hsmall hmark ht hm
    obtain ⟨w,hw,hclose⟩ := critical_in_disk_of_product (by omega : 2 ≤ n) y i
      (by norm_num : (0 : ℝ) ≤ 1) (by simp only [one_pow, mul_one]; nlinarith)
    exact (hcrit w hw).not_ge hclose
  have hap : 0 < a := lt_of_le_of_ne ha (by intro he; rw [← he] at hscalar; norm_num at hscalar)
  have hfloor := reciprocal_second_moment_floor (by omega : 3 ≤ n) y i 0
    (by simpa only [dist_zero_right] using ht) hreg
  have ha' : dist (y i) 0 = a := by
    rw [hmark,dist_zero_right,Complex.norm_real,Real.norm_of_nonneg ha]
  rw [ha'] at hfloor
  exact ⟨y,a,hap,hmark,ht,hm,hcrit,hreg,hscalar,
    critical_mass_gt_seven hn y i ha hmark ht hm hcrit,hfloor⟩

/-- The endpoint theorem is equivalent to excluding the normalized tuples
tested by the angular and exterior branches. -/
theorem degreeBound_endpoint_iff_no_violation {n : ℕ} (hn : 149 ≤ n) :
    DegreeBound n 1 ↔ ¬ ∃ (z : Fin n → ℂ) (i : Fin n) (a : ℝ), EndpointViolation z i a := by
  constructor
  · rintro h ⟨z,i,a,v⟩
    obtain ⟨w,hw,hd⟩ := h z i 0
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    simp only [Real.rpow_one,dist_zero_right,v.total,div_self hn'] at hd
    exact (v.outside w hw).not_ge hd
  · intro h z i
    by_contra hbad
    obtain ⟨y,a,v⟩ := normalize_endpoint_violation hn (by norm_num : (1 : ℝ) ≤ 1) z i hbad
    exact h ⟨y,i,a,v⟩

end Borcea
