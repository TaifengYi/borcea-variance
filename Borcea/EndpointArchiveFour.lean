import Borcea.EndpointArchiveSymbol
import Borcea.EndpointExteriorLowRatio300
import Borcea.EndpointExteriorAngularTail

namespace Borcea

/-- Bernstein coefficients on each half of the circle's real projection. -/
private theorem four_boundary (x : ℝ) (hl : -9/8≤x) (hu : x≤9/8) :
    84/100 ≤ (253329/262144)*x^0+(60433/131072)*x^1+(1343/512)*x^2+(831/512)*x^3+(-15/8)*x^4+(-3/2)*x^5 := by
  by_cases hx : x≤0
  · have hleft : 0≤(x+9/8) := by linarith
    have hright : 0≤(-x) := by linarith
    have hi : 0 ≤ (8288679/26214400:ℝ)*(x+9/8)^0*(-x)^5 +
        (584043/655360:ℝ)*(x+9/8)^1*(-x)^4 +
        (15204279/2621440:ℝ)*(x+9/8)^2*(-x)^3 +
        (3288237/1310720:ℝ)*(x+9/8)^3*(-x)^2 +
        (593319/5242880:ℝ)*(x+9/8)^4*(-x)^1 +
        (828201/6553600:ℝ)*(x+9/8)^5*(-x)^0 := by positivity
    linarith only [hi]
  have hleft : 0≤x := by linarith
  have hright : 0≤(9/8-x) := by linarith
  have hi : 0 ≤ (828201/6553600:ℝ)*x^0*(9/8-x)^5 +
        (6032289/5242880:ℝ)*x^1*(9/8-x)^4 +
        (8727207/1310720:ℝ)*x^2*(9/8-x)^3 +
        (43637169/2621440:ℝ)*x^3*(9/8-x)^2 +
        (4680759/327680:ℝ)*x^4*(9/8-x)^1 +
        (14925729/26214400:ℝ)*x^5*(9/8-x)^0 := by positivity
  linarith only [hi]

private noncomputable def fourLimit (w : ℂ) : ℂ := 1+w+3/4*w^2+3/8*w^3+3/32*w^4

private theorem four_limit_lower {w : ℂ} (hw : ‖w‖≤9/8) :
    84/100 ≤ (((3/2:ℂ)-w)*fourLimit w).re := by
  apply archive_real_disk (by norm_num : (0:ℝ)<9/8) _ _ hw
  · unfold fourLimit
    fun_prop
  intro z hz
  have hh : z.re^2+z.im^2 = (9/8:ℝ)^2 := by
    calc
      _ = Complex.normSq z := by simp [Complex.normSq_apply,pow_two]
      _ = _ := by rw [Complex.normSq_eq_norm_sq,hz]
  have hr := Complex.abs_re_le_norm z
  rw [hz,abs_le] at hr
  have h := four_boundary z.re (by linarith only [hr.1]) hr.2
  norm_num [fourLimit,pow_succ,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im] at *
  nlinarith only [h,hh,congrArg (fun t : ℝ => z.re*t) hh,congrArg (fun t : ℝ => z.re^2*t) hh,
    congrArg (fun t : ℝ => z.im^2*t) hh,congrArg (fun t : ℝ => z.re^3*t) hh,
    congrArg (fun t : ℝ => z.re*z.im^2*t) hh]

private noncomputable def betaDamping (H j : ℕ) : ℝ := ((H:ℝ)+2)^j/((H+2).ascFactorial j:ℝ)

private theorem damping_bounds (H j : ℕ) :
    0≤betaDamping H j ∧ betaDamping H j≤1 ∧
      ((H:ℝ)+2)*(1-betaDamping H j)≤(j:ℝ)*(j-1)/2 := by
  let B : ℝ := (H:ℝ)+2
  have hB : 0<B := by dsimp [B]; positivity
  induction j with
  | zero => norm_num [betaDamping,Nat.ascFactorial]
  | succ j ih =>
    have ha : 0<((H+2).ascFactorial j:ℝ) := by exact_mod_cast Nat.ascFactorial_pos H.succ j
    have hs : betaDamping H (j+1) = betaDamping H j*(B/(B+j)) := by
      simp [betaDamping,B,pow_succ,Nat.ascFactorial_succ,div_eq_mul_inv,mul_inv_rev]
      ring
    obtain ⟨h0,h1,hlo⟩ := ih
    have hB' : 0<B+j := by positivity
    have hfrac : B/(B+j) ≤ 1 := (div_le_one hB').mpr (by linarith [Nat.cast_nonneg (α:=ℝ) j])
    have hh : B*(1-B/(B+j))≤j := by
      field_simp
      nlinarith only [sq_nonneg (j:ℝ)]
    rw [hs]
    refine ⟨mul_nonneg h0 (by positivity),(mul_le_of_le_one_right h0 hfrac).trans h1,?_⟩
    have herr := mul_le_of_le_one_left (mul_nonneg hB.le (sub_nonneg.mpr hfrac)) h1
    change B*(1-betaDamping H j) ≤ _ at hlo
    change B*(1-betaDamping H j*(B/(B+j))) ≤ _
    push_cast
    nlinarith only [herr,hlo,hh]

private theorem four_row_close {H : ℕ} (hH : 294≤H) {w : ℂ} (hw : ‖w‖≤9/8) :
    ‖fourLimit w-endpointBetaRow H 4 0 (-((H:ℂ)+2)*w/4)‖≤1/75 := by
  let C (j : ℕ) : ℝ := ((4:ℕ).descFactorial j:ℝ)/4^j
  let D := betaDamping H
  have hB : (296:ℝ)≤(H:ℝ)+2 := by exact_mod_cast (show 296≤H+2 by omega)
  have hf : fourLimit w = ∑ j ∈ Finset.range 5,(C j:ℂ)*w^j := by
    norm_num [C,fourLimit,Finset.sum_range_succ,Nat.descFactorial]
  have he : endpointBetaRow H 4 0 (-((H:ℂ)+2)*w/4) =
      ∑ j ∈ Finset.range 5,((C j * D j:ℝ):ℂ)*w^j := by
    apply Finset.sum_congr rfl
    intro j _
    rw [betaRadialCoeff_rising _ _ _ _ (Nat.zero_le _)]
    rw [show -(-((H:ℂ)+2)*w/4)=((H:ℂ)+2)*w/4 by ring,div_pow,mul_pow]
    simp only [Nat.zero_add,Nat.one_ascFactorial,C,D,betaDamping,Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    ring
  rw [hf,he,←Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j ∈ Finset.range 5,C j*((j:ℝ)*(j-1)/2)/296*(9/8)^j := by
      apply Finset.sum_le_sum
      intro j _
      obtain ⟨_,h1,hlo⟩ := damping_bounds H j
      change D j≤1 at h1
      change ((H:ℝ)+2)*(1-D j) ≤ _ at hlo
      have hdel : 1-D j≤(j:ℝ)*(j-1)/2/296 := (le_div_iff₀ (by norm_num)).mpr (by
        linarith only [hlo,mul_le_mul_of_nonneg_right hB (sub_nonneg.mpr h1)])
      have hC : 0≤C j := by dsimp [C]; positivity
      rw [Complex.ofReal_mul,←sub_mul,←Complex.ofReal_mul,←Complex.ofReal_sub,norm_mul,
        Complex.norm_real,Real.norm_of_nonneg (by nlinarith only [mul_le_of_le_one_right hC h1]),norm_pow]
      have hc := mul_le_mul_of_nonneg_left hdel hC
      exact mul_le_mul (by nlinarith only [hc]) (pow_le_pow_left₀ (norm_nonneg _) hw _) (by positivity)
        (by nlinarith only [hc,mul_nonneg hC (sub_nonneg.mpr h1)])
    _ ≤ _ := by norm_num [C,Finset.sum_range_succ,Nat.descFactorial]

/-- The four-large-displacement leading beta row is uniformly separated from zero
on the normalized disk of radius 9/8, starting at 294 small displacements. -/
theorem endpointBeta_four_disk {H : ℕ} (hH : 294≤H) (u : ℂ)
    (hu : 4*‖u‖≤(9/8)*((H:ℝ)+2)) : 3/10≤‖endpointBetaRow H 4 0 u‖ := by
  let w : ℂ := -4*u/((H:ℂ)+2)
  have hb : (0:ℝ)<(H:ℝ)+2 := by positivity
  have hbC : (H:ℂ)+2≠0 := by exact_mod_cast (show H+2≠0 by omega)
  have hn : ‖(H:ℂ)+2‖=(H:ℝ)+2 := by simpa using Complex.norm_natCast (H+2)
  have hw : ‖w‖≤9/8 := by
    dsimp [w]
    rw [norm_div,norm_mul,hn,div_le_iff₀ hb]
    norm_num; exact hu
  have he := four_row_close hH hw
  have heq : -((H:ℂ)+2)*w/4=u := by dsimp [w]; field_simp
  rw [heq] at he
  have h := (four_limit_lower hw).trans (Complex.re_le_norm _)
  rw [norm_mul] at h
  have hmul := norm_sub_le (3/2:ℂ) w
  norm_num at hmul
  have hth := norm_add_le (fourLimit w-endpointBetaRow H 4 0 u) (endpointBetaRow H 4 0 u)
  rw [sub_add_cancel] at hth
  nlinarith only [h,he,hth,mul_le_mul_of_nonneg_right (show ‖(3/2:ℂ)-w‖ ≤ 21/8 by linarith only [hw,hmul]) (norm_nonneg (fourLimit w))]

private theorem four_tail {H : ℕ} (b : Fin H → ℂ) (u : ℂ)
    (hu : 4*‖u‖≤(9/8)*((H:ℝ)+2)) (hy : (∑ j, ‖b j‖)/(H:ℝ)≤1/39) :
    ‖∑ l∈Finset.range H, betaSymmetric b (l+1)/(H.choose (l+1):ℂ)*endpointBetaRow H 4 (l+1) u‖≤59/200 := by
  let c (j : ℕ) : ℝ := ((4:ℕ).descFactorial j:ℝ)*(9/32)^j
  let y := (∑ j,‖b j‖)/(H:ℝ)
  change y≤1/39 at hy
  have hy0 : 0≤y := by dsimp [y]; positivity
  have hc (j : ℕ) : 0≤c j := by dsimp [c]; positivity
  have hrow (k : ℕ) (hk : k≤H) : ‖endpointBetaRow H 4 k u‖ ≤
      ∑ j ∈ Finset.range 5, ((j+k).choose k:ℝ)*c j := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j _
    have hcoeff : (4:ℕ).choose j*(k+1).ascFactorial j =
        (4:ℕ).descFactorial j*(j+k).choose k := by
      rw [Nat.ascFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
        Nat.add_comm k j,Nat.choose_symm_add (a:=j) (b:=k)]
      ring
    have hden : (0:ℝ)<((H+2).ascFactorial j:ℝ) := by exact_mod_cast Nat.ascFactorial_pos H.succ j
    have hpow := pow_le_pow_left₀ (norm_nonneg u) (show ‖u‖≤(9/32)*((H:ℝ)+2) by linarith only [hu]) j
    rw [mul_pow] at hpow
    have hh : ((H:ℝ)+2)^j≤((H+2).ascFactorial j:ℝ) := by exact_mod_cast Nat.pow_succ_le_ascFactorial (H+2) j
    have ht := hpow.trans (mul_le_mul_of_nonneg_left hh (by positivity))
    rw [betaRadialCoeff_rising _ _ _ _ hk,norm_mul,norm_pow,norm_neg]
    push_cast
    simp only [norm_div,norm_mul,Complex.norm_natCast]
    rw [←Nat.cast_mul, hcoeff, Nat.cast_mul]
    dsimp only [c]
    rw [div_mul_eq_mul_div,div_le_iff₀ hden]
    nlinarith only [mul_le_mul_of_nonneg_left ht
      (show 0≤(((4:ℕ).descFactorial j:ℝ)*((j+k).choose k:ℝ)) by positivity)]
  have hfirst : archiveAngularRowMass 4 c y 1 ≤ 10*y := by
    have he : archiveAngularRowMass 4 c y 1 =
        y*(∑ j∈Finset.range 5, ((j+1).choose 1:ℝ)*c j) := by
      simp [archiveAngularRowMass,Finset.mul_sum,mul_assoc]
    rw [he]
    have hs : (∑ j∈Finset.range 5, ((j+1).choose 1:ℝ)*c j)≤10 := by
      norm_num [c,Finset.sum_range_succ,Nat.descFactorial]
    linarith only [mul_le_mul_of_nonneg_left hs hy0]
  have hsum := archive_angular_tail 4 1 c hc hy0 (show y≤1/8 by linarith only [hy])
    (by norm_num : (1/8:ℝ)<1) (by norm_num; linarith only [hy]) H
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ l∈Finset.range H, archiveAngularRowMass 4 c y (1+l) := by
      apply Finset.sum_le_sum
      intro l hl
      have hlH : l+1≤H := by simpa using hl
      have hsym : ‖betaSymmetric b (l+1)/(H.choose (l+1):ℂ)‖≤y^(l+1) := by
        rw [norm_div,Complex.norm_natCast,div_le_iff₀ (by exact_mod_cast Nat.choose_pos hlH),mul_comm]
        exact beta_coefficient_abs b (l+1)
      rw [norm_mul]
      apply (mul_le_mul hsym (hrow (l+1) (by simpa using hl)) (norm_nonneg _) (by positivity)).trans_eq
      rw [archiveAngularRowMass,Finset.mul_sum,Nat.add_comm 1 l]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ _ := by
      apply hsum.trans
      apply (div_le_iff₀ (by norm_num)).mpr
      linarith only [hfirst,hy]

/-- The quartic beta symbol and the summed ordinary-factor tails exclude any
mark whose distance budget permits at most four large displacements. -/
theorem EndpointViolation.five_mul_radius_le_degree_add_39 {n : ℕ} (hn : 300≤n)
    {z : Fin n → ℂ} {i : Fin n} {a : ℝ} (V : EndpointViolation z i a) :
    5*a ≤ (n:ℝ)+39 := by
  by_contra! ha
  have hN : (300:ℝ)≤n := by exact_mod_cast hn
  obtain ⟨H,p,b,u,hcard,hu,hbudget,habs⟩ := V.betaWitness (by omega) (T:=8) (by norm_num)
  have hbc := Finset.sum_nonneg (s:=Finset.univ) (fun (j : Fin H) _ => norm_nonneg (b j))
  have hcR : (H:ℝ)+p+1=n := by exact_mod_cast hcard
  have hp : p≤4 := by
    by_contra! hp
    have h5 : (5:ℝ)≤p := by exact_mod_cast (show 5≤p by omega)
    linarith only [hbudget,hbc,ha,hN,mul_le_mul_of_nonneg_right h5
      (show 0≤a-8 by linarith only [ha,hN])]
  have hpR : (p:ℝ)≤4 := by exact_mod_cast hp
  have hH : 0<(H:ℝ) := by linarith only [hcR,hpR,hN]
  have hhalf : ‖u‖≤((H:ℝ)+2)/2 := by
    linarith only [hu,(V.radius_lt_three_sevenths (by omega)).1,hcR,hpR,hN]
  let y := (∑ j, ‖b j‖)/(H:ℝ)
  have hy : 0≤y := by dsimp [y]; positivity
  have hHy : (H:ℝ)*y=∑ j, ‖b j‖ := by dsimp [y]; field_simp
  have hex : Real.exp (1-a) ≤ 1/1000 := by
    rw [show 1-a=-(a-1) by ring,Real.exp_neg,inv_eq_one_div]
    have hx := Real.sum_le_exp_of_nonneg (x:=(10:ℝ)) (by norm_num) 6
    norm_num [Finset.sum_range_succ,Nat.factorial] at hx
    exact one_div_le_one_div_of_le (by norm_num) ((by linarith only [hx] : (1000:ℝ)≤Real.exp 10).trans
      (Real.exp_le_exp.mpr (by linarith only [ha,hN])))
  by_cases hsmall : p≤3
  · have hp3 : (p:ℝ)≤3 := by exact_mod_cast hsmall
    have hreserve : 7*(218/200)*((H:ℝ)+2) ≤ 8*H := by linarith only [hcR,hp3,hN]
    have hkeep : (p:ℝ)*a+7*(218/200)*((H:ℝ)+2)*y < ((H:ℝ)+2)*(218/200) := by
      have hh := mul_le_mul_of_nonneg_right hreserve hy
      rw [mul_assoc (8:ℝ),hHy] at hh
      nlinarith only [hbudget,hh,hcR,hp3,hN]
    exact LowRatioDisk.endpointBeta_reserve_impossible_seven (by omega) (Or.inl (by omega))
      hsmall V.radius_pos hu hhalf hkeep (habs.trans hex)
  obtain rfl : p=4 := by omega
  norm_num at hcR hbudget
  have hrad : 4*‖u‖≤(9/8)*((H:ℝ)+2) := by linarith only [hcR,hN,hbudget,hbc,hu]
  have hy' : y≤1/39 := (div_le_iff₀ hH).mpr (by linarith only [hbudget,ha,hcR,hN])
  have htail := four_tail b u hrad hy'
  have hlow := endpointBeta_four_disk (by omega) u hrad
  rw [Finset.sum_range_succ',show betaSymmetric b 0/(H.choose 0:ℂ)=1 by simp [betaSymmetric],one_mul] at habs
  let tail := ∑ j∈Finset.range H, betaSymmetric b (j+1)/(H.choose (j+1):ℂ)*endpointBetaRow H 4 (j+1) u
  have hdiff := norm_sub_le (tail+endpointBetaRow H 4 0 u) tail
  rw [add_sub_cancel_left] at hdiff
  change ‖tail+endpointBetaRow H 4 0 u‖≤_ at habs
  change ‖tail‖≤59/200 at htail
  linarith only [hdiff,habs,hex,hlow,htail]

/-- Uniform form of the count-four radius exclusion from degree 300. -/
theorem EndpointViolation.exterior_ratio_gt_twenty_two_fifths_300 {n : ℕ} (hn : 300≤n)
    {z : Fin n → ℂ} {i : Fin n} {a : ℝ} (V : EndpointViolation z i a) :
    22/5 < (n:ℝ)/a := by
  apply (lt_div_iff₀ V.radius_pos).mpr
  have hN : (300:ℝ)≤n := by exact_mod_cast hn
  linarith only [V.five_mul_radius_le_degree_add_39 hn,hN]

end Borcea

