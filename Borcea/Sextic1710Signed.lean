import Borcea.Sextic1710SignedScore

namespace Borcea.FiniteExclusions
open BorceaVariance SignedCoefficient

/-- Rational form of the signed quadratic correction in the finite-degree checker. -/
def Box.rejectsSignedCoefficient (b : Box) (m : ℕ) (M V H : ℚ) : Bool :=
  decide (0<b.al ∧ 0<b.rl ∧ 0≤b.sl ∧ b.ah*b.rh≤1 ∧ 0<H+b.al^2*b.sl ∧
    0≤quadraticLower m b ∧ score m b M V H < 1)

/-- A physical marked tuple with the stated variance, product and signed-moment
bounds cannot occupy any cell rejected by rule 16. -/
theorem signed_coefficient_box_sound {m : ℕ} (hm : 2≤m) (z : Fin (m+1) → ℂ) (i : Fin (m+1))
    {a : ℝ} (hi : z i=(a:ℂ)) (hd : (rootPoly z).derivative.eval (z i)≠0)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hc : ∑ j, ζ j=0) (hfar : ∀ j, 1<‖(a:ℂ)-ζ j‖) {b : Box} {M V H : ℚ}
    (hb : b.Contains a ‖mean (reciprocalFamily a ζ)‖ (secondMoment (reciprocalFamily a ζ)))
    (hM : ∏ j, ‖z j‖ ≤ M) (hV : secondMoment ζ ≤ V)
    (hH : (H:ℝ) ≤ 2*a*(mean (reciprocalFamily a ζ)).re-a^2*secondMoment (reciprocalFamily a ζ)) :
    b.rejectsSignedCoefficient m M V H = false := by
  unfold Box.rejectsSignedCoefficient; rw [decide_eq_false_iff_not]
  rintro ⟨hal0,hrl0,hsl0,hhu,hphase,hL0,accept⟩
  let q := reciprocalFamily a ζ
  have hm0 : 0<m := by omega
  have hal : 0<(b.al:ℝ) := by exact_mod_cast hal0
  have hrl : 0<(b.rl:ℝ) := by exact_mod_cast hrl0
  have hsl : 0≤(b.sl:ℝ) := by exact_mod_cast hsl0
  have hhu' : (b.ah:ℝ)*(b.rh:ℝ)≤1 := by exact_mod_cast hhu
  have ⟨h1,h2,h3,h4,h5,h6⟩ := hb
  have ha := hal.trans_le h1
  have hr : 0<‖mean q‖ := hrl.trans_le h3
  have hμ := norm_pos_iff.mp hr
  have hHa : a*‖mean q‖ ≤ (b.ah:ℝ)*(b.rh:ℝ) := mul_le_mul h2 h4 hr.le (ha.le.trans h2)
  have hHa' : (b.al:ℝ)*(b.rl:ℝ) ≤ a*‖mean q‖ := mul_le_mul h1 h3 hrl.le ha.le
  let d := upperRoot (endpointSquare b V H)
  let ε := upperRoot (phaseSquare b H)
  have hd0 : (0:ℝ)≤d := by exact_mod_cast (upperRoot_spec (endpointSquare b V H)).1
  have he0 : (0:ℝ)≤ε := by exact_mod_cast (upperRoot_spec (phaseSquare b H)).1
  have hne (j : Fin m) : (a:ℂ)-ζ j ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans (hfar j))
  have hδ := norm_le_upperRoot (endpoint_bound hm0 a ζ hc hne b V H hal.le hrl.le hb hV hH)
  have hε := norm_le_upperRoot (phase_bound a q b H hal hrl hsl hb hH (by exact_mod_cast hphase))
  have hK := physical_kernel m b (mul_nonneg hal.le hrl.le) hHa' hHa hhu'
  have hL := quadratic_lower hm a ζ hfar b hrl hb
  have hL' : (0:ℝ)≤quadraticLower m b := by exact_mod_cast hL0
  let J := jointProduct (fun k => z (i.succAbove k)) q
  have hP := physical_joint_product_bound hm0 z i hi q hM
  have phys := signed_coefficient_integral_test hm q hμ ha.le (hHa.trans hhu') hδ hε hK.2 hK.1 hL hL' J
    (physical_origin_identity z i hi hd ζ hζ) hP
  have hv0 := centeredVariance_nonneg hm0 q
  let v := b.sh-b.rl^2
  have hv : centeredVariance q ≤ (b.sh:ℝ)-(b.rl:ℝ)^2 := sub_le_sub h6 (pow_le_pow_left₀ hrl.le h3 2)
  have hV' : centeredVariance q ≤ (v:ℝ) := by simpa [v] using hv
  have hE := physical_error m b (mul_nonneg ha.le hr.le) hHa (d:=d) (ε:=ε) hd0 he0
  have htail := physical_tail hm b a q ha.le h2 (d:=d) hd0 hv
  have htail0 : 0 ≤ ∑ k ∈ Finset.Ico 3 (m+1),
      (a^2*centeredVariance q*((k:ℝ)-1)/((m:ℝ)-1))^((k:ℝ)/2)*integralPowerSum k (m-k) (d:ℝ) := by
    apply Finset.sum_nonneg; intro k hk
    have hk' : 0≤(k:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1≤k by have := (Finset.mem_Ico.mp hk).1; omega))
    have hm' : 0≤(m:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1≤m by omega))
    unfold integralPowerSum; positivity
  have htail' := mul_le_mul hHa htail htail0 (mul_nonneg (ha.le.trans h2) (hr.le.trans h4))
  have hroot : Real.sqrt (secondMoment q) ≤ (upperRoot b.sh:ℝ) := by
    apply (Real.sqrt_le_left (by exact_mod_cast (upperRoot_spec b.sh).1)).2
    exact h6.trans (by exact_mod_cast (upperRoot_spec b.sh).2)
  have hM0 := (Finset.prod_nonneg (fun j (_ : j ∈ Finset.univ) => norm_nonneg (z j))).trans hM
  have hcore := mul_le_mul (mul_le_mul_of_nonneg_left h4 hM0)
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot m) (pow_nonneg (Real.sqrt_nonneg _) m)
    (mul_nonneg hM0 (hr.le.trans h4))
  have hpref := mul_le_mul (pow_le_pow_left₀ ha.le h2 2) hV' hv0 (sq_nonneg _)
  have herr := mul_le_mul hpref hE.2 hE.1 (mul_nonneg (sq_nonneg _) (hv0.trans hV'))
  have herr' := mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg m : (0:ℝ)≤m)
  have hsub := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hal.le h1 2) (mul_nonneg hK.1 hL')
  have hscore : 1≤(score m b M V H:ℝ) := by
    unfold score; push_cast only [Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_div,Rat.cast_pow,
      Rat.cast_ofNat,Rat.cast_natCast]
    rw [show (b.sh:ℝ)-(b.rl:ℝ)^2=(v:ℝ) by simp [v]]
    change 1 ≤ (M:ℝ)*b.rh*(upperRoot b.sh:ℝ)^m+(d:ℝ)^(m+1)+(b.ah:ℝ)^2*(m:ℝ)/2*(v:ℝ)*
      (error m b d ε:ℝ)+(b.ah:ℝ)*b.rh*(tail m b d:ℝ)-(b.al:ℝ)^2*(kernel m b:ℝ)*(quadraticLower m b:ℝ)
    change 1 ≤ _+(d:ℝ)^(m+1)-a^2*(kernel m b:ℝ)*(quadraticLower m b:ℝ)+
      (m:ℝ)*a^2*centeredVariance q/2*phaseError m (a*‖mean q‖) (d:ℝ) (ε:ℝ)+_ at phys
    nlinarith only [phys,hcore,herr',hsub,htail']
  exact (not_lt_of_ge hscore) (by exact_mod_cast accept)

end Borcea.FiniteExclusions