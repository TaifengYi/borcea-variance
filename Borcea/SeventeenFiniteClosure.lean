import Borcea.FiveThirdsExterior
import Borcea.FiniteExterior
import Borcea.SeventeenTenthsCritical

namespace Borcea.FiniteExclusions

open BorceaVariance

/-- The linear part of the reciprocal expansion cancels over centered critical points. -/
theorem centered_scaled_reciprocal {m : ℕ} (hm : 0 < m) {a K : ℝ} (ha0 : 0 < a)
    (hK : 2 ≤ (K-1)*a)
    (ζ : Fin m → ℂ) (hc : ∑ j, ζ j = 0) (hf : ∀ j, 1 ≤ ‖(a:ℂ)-ζ j‖) :
    a^2 * secondMoment (reciprocalFamily a ζ) ≤ 1 + K * secondMoment ζ := by
  let q := reciprocalFamily a ζ
  have hpoint (j) : a^2 * ‖q j‖^2 ≤ 1+2*(ζ j).re/a+K*‖ζ j‖^2 := by
    have hne : (a:ℂ)-ζ j ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (hf j))
    have hq : ‖q j‖ ≤ 1 := by
      rw [show q j = ((a:ℂ)-ζ j)⁻¹ from rfl,norm_inv]
      exact inv_le_one_of_one_le₀ (hf j)
    have id : (a:ℂ)*q j = 1+ζ j*q j := by
      change (a:ℂ)*((a:ℂ)-ζ j)⁻¹ = _
      dsimp [q,reciprocalFamily]
      field_simp [hne]
      ring
    have id₂ : (a:ℂ)*(ζ j*q j) = ζ j+(ζ j)^2*q j := by
      linear_combination (ζ j)*id
    have hreal := congrArg Complex.re id₂
    simp only [Complex.re_ofReal_mul,Complex.add_re] at hreal
    have hab : ((ζ j)^2*q j).re ≤ ‖ζ j‖^2 := (Complex.re_le_norm ((ζ j)^2*q j)).trans (by
      rw [norm_mul,norm_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) hq)
    have hre : a*(ζ j*q j).re ≤ (ζ j).re+‖ζ j‖^2 := by linarith
    have hn := congrArg (fun u : ℂ => ‖u‖^2) id
    have hone (v : ℂ) : ‖1+v‖^2 = 1+2*v.re+‖v‖^2 := by
      simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
        Complex.one_re,Complex.one_im,zero_add]
      ring
    simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg ha0.le,mul_pow,hone] at hn
    have hb := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hq 2) (sq_nonneg ‖ζ j‖)
    apply (le_of_mul_le_mul_left _ ha0)
    field_simp [ha0.ne']
    simp only [one_pow,mul_one] at hb
    nlinarith only [congrArg (a*·) hn,hre,
      mul_le_mul_of_nonneg_left hb ha0.le,mul_le_mul_of_nonneg_right hK (sq_nonneg ‖ζ j‖)]
  have he := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hpoint j)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,← Finset.sum_div,
    ← Finset.mul_sum,← Complex.re_sum,hc,Complex.zero_re,mul_zero,zero_div,add_zero,
    ← Finset.mul_sum,sum_sq_eq_card_mul_secondMoment hm q,sum_sq_eq_card_mul_secondMoment hm ζ] at he
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at he
  apply le_of_mul_le_mul_left (a := (m:ℝ)) _ (by exact_mod_cast hm)
  linarith only [he]

theorem seventeenTenths_ordinary_cap {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) (c : ℂ)
    (hc : ∑ j, z j = 0) (hcost : ∑ j, dist (z j) c^(17/10:ℝ) ≤ n)
    {V : ℝ} (hV : 0 ≤ V) (hdim : (n:ℝ)^3 ≤ V^17) :
    (∑ j, ‖z j‖^2)/(n:ℝ) ≤ V := by
  have hp (j) : dist (z j) c^(3/10:ℝ) ≤ V := by
    have h := Finset.single_le_sum (fun j _ => Real.rpow_nonneg
      (dist_nonneg (x := z j) (y := c)) (17/10:ℝ)) (Finset.mem_univ j)
    apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg dist_nonneg _) hV (by decide : (17:ℕ)≠0)).mp
    have b := (pow_le_pow_left₀ (Real.rpow_nonneg dist_nonneg _) (h.trans hcost) 3).trans hdim
    rw [← Real.rpow_mul_natCast dist_nonneg] at b ⊢
    norm_num at b ⊢
    exact b
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => mul_le_mul_of_nonneg_right (hp j)
    (Real.rpow_nonneg (show 0 ≤ dist (z j) c from dist_nonneg) (17/10:ℝ)))
  simp only [← Real.rpow_add_of_nonneg dist_nonneg (by norm_num : 0 ≤ (3/10:ℝ))
    (by norm_num : 0 ≤ (17/10:ℝ)),show (3/10:ℝ)+17/10 = (2:ℕ) by norm_num,Real.rpow_natCast,
    ← Finset.mul_sum] at hs
  have ht := hs.trans (mul_le_mul_of_nonneg_left hcost hV)
  have hz := QuadraticTangZhang.centered_sum_norm_sq z hc c 1
  simp only [Complex.ofReal_one,one_mul,one_pow,← dist_eq_norm,dist_comm c] at hz
  apply (div_le_iff₀ (by exact_mod_cast hn : 0 < (n:ℝ))).2
  nlinarith only [ht,hz,mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) (sq_nonneg ‖c‖)]

theorem seventeenTenths_factor_power {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) (c : ℂ)
    (hc : ∑ j, z j = 0) (hcost : ∑ j, ‖z j-c‖^(17/10:ℝ) ≤ n)
    (a : ℝ) (ζ : Fin (n-1) → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots)
    (hf : ∀ j, 1 ≤ ‖(a:ℂ)-ζ j‖) :
    factorMean (reciprocalFamily a ζ) a 1 ≤ (secondMoment (reciprocalFamily a ζ))^(4/11:ℝ) := by
  have h := seventeenTenths_criticalSharp hn z c hc hcost
  rw [← hζ] at h
  simp only [Multiset.map_coe,Multiset.sum_coe,List.map_ofFn,List.sum_ofFn,Function.comp_def] at h
  have ha : 0 ≤ (n:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ n by omega))
  have hu : 0 ≤ (∑ i, ‖z i‖^2)/(n:ℝ) := by positivity
  have hd := div_nonneg (mul_nonneg (by positivity : 0 ≤ 22/49*(n:ℝ)^(-(3/11):ℝ)) hu) ha
  have hb := factor_mean_holder_power (by omega : 0 < n-1) a ζ
    (by constructor <;> norm_num : (11/7:ℝ).HolderConjugate (11/4)) (by norm_num) hf
  dsimp only at hb h
  rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at hb
  have hx : ((∑ i, ‖ζ i‖^(11/7:ℝ))/((n:ℝ)-1))^(7/11:ℝ) ≤ 1 :=
    Real.rpow_le_one (div_nonneg (by positivity) ha) (by linarith) (by norm_num)
  norm_num only [show (1/(11/7):ℝ)=7/11 by norm_num,show (1/(11/4):ℝ)=4/11 by norm_num] at hb
  have hs := Real.rpow_nonneg (QuadraticTangZhang.secondMoment_nonneg (reciprocalFamily a ζ)) (4/11:ℝ)
  exact hb.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hx hs)

/-- A degree band shares a single rational primitive certificate. The two moment bounds are
taken from the same centered tuple and critical family. -/
private theorem radius_of_band {m l u : ℕ} (hl : 10 ≤ l) (hm : l ≤ m) (hmu : m+1 ≤ u)
    (z : Fin (m+1) → ℂ) (i : Fin (m+1)) (a : ℝ) (hi : z i = (a:ℂ)) (c : ℂ)
    (hc : ∑ j, z j = 0) (hh : ∑ j, dist (z j) c^(17/10:ℝ) < (m+1:ℕ))
    (hf : ∀ w, (rootPoly z).derivative.eval w = 0 → 1 ≤ dist (z i) w)
    (A V K S k : ℝ) (hA : 0 < A) (hV : 0 ≤ V) (hdim : (u:ℝ)^3 ≤ V^17)
    (hK0 : 1 ≤ K) (hK : 2 ≤ (K-1)*A) (hS : 1+K*V ≤ A^2*S) (hS1 : S ≤ 1)
    (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (hk : S^4 ≤ k^11)
    (hg : 0 < 1-k-k/((l:ℝ)-1))
    (ht : k^10 + S^5 + (1+K*V)/((1-k-k/((l:ℝ)-1))^2*((l:ℝ)+1)) < 1) : a < A := by
  by_contra! hA'
  have ha : 0 < a := hA.trans_le hA'
  have hn : 2 ≤ m+1 := by omega
  have hmR : (l:ℝ) ≤ m := by exact_mod_cast hm
  have hlR : (10:ℝ) ≤ l := by exact_mod_cast hl
  have hU := seventeenTenths_ordinary_cap (by omega : 0 < m+1) z c hc hh.le hV
    ((pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hmu) 3).trans hdim)
  have hrat : (((m+1:ℕ):ℝ)-2)/(((m+1:ℕ):ℝ)-1) ≤ 1 := by
    push_cast
    apply (div_le_one (by linarith)).2
    linarith
  obtain ⟨ζ,hζ,f⟩ := physical_feasibility_of_cap hn z i a ha.le hi hc V V hU
    (mul_le_of_le_one_left hV hrat) hf
  have hfar (j) : 1 ≤ ‖(a:ℂ)-ζ j‖ := by
    have hw : ζ j ∈ (rootPoly z).derivative.roots := by rw [← hζ]; simp
    simpa [hi,dist_eq_norm] using hf _ (Polynomial.isRoot_of_mem_roots hw)
  have hcent : (rootPoly z).roots.sum = 0 := by
    simpa only [rootPoly_roots_eq,Multiset.sum_coe,List.sum_ofFn] using hc
  have hzero := critical_root_sum_zero (rootPoly z) (by simpa [rootPoly] using hn) hcent
  rw [← hζ] at hzero
  simp only [Multiset.sum_coe,List.sum_ofFn] at hzero
  have hgap := critical_quadratic_gap hn z hcent
  rw [rootPoly_roots_eq,← hζ] at hgap
  simp only [Multiset.map_coe,Multiset.sum_coe,List.map_ofFn,List.sum_ofFn,Function.comp_def,
    Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at hgap
  have hov : secondMoment ζ ≤ V := by
    have hz := hgap.trans ((sub_le_self _ (by positivity)).trans (by simpa using hU))
    simpa only [secondMoment,QuadraticTangZhang.secondMoment,Complex.normSq_eq_norm_sq,
      Nat.add_sub_cancel] using hz
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  have hs0 : 0 ≤ s := QuadraticTangZhang.secondMoment_nonneg _
  have hy : a^2*s ≤ 1+K*V := (centered_scaled_reciprocal (by omega) ha
    (hK.trans (mul_le_mul_of_nonneg_left hA' (by linarith))) ζ hzero hfar).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hov (by linarith)) _)
  have hs : s ≤ S := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hA)).1
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA.le hA' 2) hs0).trans (hy.trans hS)
  have hps : s^(4/11:ℝ) ≤ k := by
    apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg hs0 _) hk0 (by decide : (11:ℕ)≠0)).mp
    rw [← Real.rpow_mul_natCast hs0,show (4/11:ℝ)*(11:ℕ)=(4:ℕ) by norm_num,Real.rpow_natCast]
    exact (pow_le_pow_left₀ hs0 hs 4).trans hk
  have hκ := (seventeenTenths_factor_power hn z c hc (by simpa only [dist_eq_norm] using hh.le) a ζ hζ hfar).trans hps
  have hg' : 1-k-k/((l:ℝ)-1) ≤ 1-k-k/((m:ℝ)-1) :=
    sub_le_sub_left (div_le_div_of_nonneg_left hk0 (by linarith) (by linarith)) _
  have hcost := trial_cost_mono_unit (by omega : 0 < m+1) (by norm_num : 0 < (33/20:ℝ))
    (by norm_num : (33/20:ℝ) ≤ 17/10) (fun j => dist (z j) c) (fun _ => dist_nonneg) hh
  have hprod : ∏ j, ‖z j‖ ≤ 1 := by
    simpa [rootPoly,Polynomial.eval_prod] using
      (strict_centroid_product_33_20 z c hc (by simpa only [dist_eq_norm] using hcost)).le
  have hd : (rootPoly z).derivative.eval (z i) ≠ 0 := by
    intro h
    have impossible := hf _ h
    norm_num at impossible
  have phys := direct_linear_physical_test (by omega) z i hi hd ζ hζ hκ (hg.trans_le hg') hprod
  change 1 ≤ k^m+((m:ℝ)/((m:ℝ)+1))*(1*‖mean q‖*(Real.sqrt s)^m)+
    a^2*s/((1-k-k/((m:ℝ)-1))^2*((m:ℝ)+1)) at phys
  have hm10 : 10 ≤ m := hl.trans hm
  have hpow := pow_le_pow_of_le_one hk0 hk1 hm10
  have hr : ‖mean q‖ ≤ 1 := by
    have hr' : ‖mean q‖^2 ≤ s := f.mean_square
    nlinarith [sq_nonneg (‖mean q‖-1)]
  have hcoeff : ((m:ℝ)/((m:ℝ)+1))*(1*‖mean q‖) ≤ 1 :=
    mul_le_one₀ ((div_le_one (by positivity)).2 (by linarith)) (by positivity) (by simpa using hr)
  have hpow2 : (Real.sqrt s)^m ≤ S^5 := by
    calc
      _ ≤ (Real.sqrt s)^10 := pow_le_pow_of_le_one (Real.sqrt_nonneg _)
        ((Real.sqrt_le_left (by norm_num)).2 (by nlinarith)) hm10
      _ = s^5 := by rw [show 10=2*5 by decide,pow_mul,Real.sq_sqrt hs0]
      _ ≤ _ := pow_le_pow_left₀ hs0 hs _
  have hmid := (mul_le_of_le_one_left (pow_nonneg (Real.sqrt_nonneg _) m) hcoeff).trans hpow2
  have hfin := div_le_div₀ (show 0 ≤ 1+K*V by
    have : 0 ≤ K := by linarith
    positivity) hy (show 0 < (1-k-k/((l:ℝ)-1))^2*((l:ℝ)+1) by positivity)
      (mul_le_mul (pow_le_pow_left₀ hg.le hg' 2) (by linarith : (l:ℝ)+1 ≤ (m:ℝ)+1)
        (by positivity) (sq_nonneg _))
  linarith only [phys,hpow,hmid,hfin,ht]

/-- Upper endpoint of the normalized radius interval to be covered by a finite certificate. -/
def finiteRadius1710 (n : ℕ) : ℚ :=
  if n ≤ 20 then 5 else if n ≤ 32 then 9/2 else if n ≤ 60 then 4
  else if n ≤ 100 then 7/2 else if n ≤ 140 then 13/4 else 63/20

/-- Uniform exterior exclusion, with no subdivision in any of the reciprocal coordinates. -/
theorem seventeenTenths_finite_radius {n : ℕ} (hn : 3 ≤ n) (hN : n ≤ 350)
    (z : Fin n → ℂ) (i : Fin n) (a : ℝ) (hi : z i = (a:ℂ)) (c : ℂ)
    (hc : ∑ j, z j = 0) (hh : ∑ j, dist (z j) c^(17/10:ℝ) < n)
    (hf : ∀ w, (rootPoly z).derivative.eval w = 0 → 1 ≤ dist (z i) w) :
    a < (finiteRadius1710 n:ℝ) := by
  by_cases h20 : n ≤ 20
  · have h := mark_lt_five hn h20 z i c hc (trial_cost_mono_unit (by omega)
      (by norm_num : 0 < (33/20:ℝ)) (by norm_num) _ (fun _ => dist_nonneg) hh) hf
    have hle : a ≤ ‖z i‖ := by simpa [hi] using le_abs_self a
    simpa [finiteRadius1710,h20] using hle.trans_lt h
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  by_cases h32 : m+1 ≤ 32
  · have h := radius_of_band (l:=20) (u:=32) (by decide) (by omega) (by omega)
      z i a hi c hc hh hf (9/2) (185/100) (145/100) (182/1000) (539/1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simpa [finiteRadius1710,h20,h32] using h
  by_cases h60 : m+1 ≤ 60
  · have h := radius_of_band (l:=32) (u:=60) (by decide) (by omega) (by omega)
      z i a hi c hc hh hf (4) (206/100) (3/2) (256/1000) (61/100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simpa [finiteRadius1710,h20,h32,h60] using h
  by_cases h100 : m+1 ≤ 100
  · have h := radius_of_band (l:=60) (u:=100) (by decide) (by omega) (by omega)
      z i a hi c hc hh hf (7/2) (226/100) (158/100) (374/1000) (7/10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simpa [finiteRadius1710,h20,h32,h60,h100] using h
  by_cases h140 : m+1 ≤ 140
  · have h := radius_of_band (l:=100) (u:=140) (by decide) (by omega) (by omega)
      z i a hi c hc hh hf (13/4) (24/10) (162/100) (463/1000) (756/1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simpa [finiteRadius1710,h20,h32,h60,h100,h140] using h
  by_cases h179 : m+1 ≤ 179
  · have h := radius_of_band (l:=140) (u:=179) (by decide) (by omega) (by omega)
      z i a hi c hc hh hf (63/20) (5/2) (164/100) (514/1000) (786/1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simpa [finiteRadius1710,h20,h32,h60,h100,h140] using h
  by_cases h243 : m+1 ≤ 243
  · have h := radius_of_band (l:=179) (u:=243) (by decide) (by omega) (by omega)
      z i a hi c hc hh hf (63/20) (264/100) (164/100) (538/1000) (799/1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simpa [finiteRadius1710,h20,h32,h60,h100,h140] using h
  have h := radius_of_band (l:=243) (u:=350) (by decide) (by omega) (by omega)
      z i a hi c hc hh hf (63/20) (282/100) (164/100) (568/1000) (815/1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa [finiteRadius1710,h20,h32,h60,h100,h140] using h

end Borcea.FiniteExclusions
