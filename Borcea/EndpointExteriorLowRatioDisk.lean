import Borcea.EndpointExteriorLeading
import Borcea.EndpointExteriorRelative
import Mathlib.Data.Nat.Dist

namespace Borcea.LowRatioDisk

private def diskAlphas : Array ℕ := #[0,0,109,145]
private def diskMultiplier (p : ℕ) : ℕ := min 200 (diskAlphas[p]?.getD 200)

private def diskNumerator (p j : ℕ) : ℕ := 218*(p-j)

private def diskWeight (p j : ℕ) : ℕ :=
  500*Nat.dist (diskNumerator p j) (diskMultiplier p*p)+(if p≤370 then 370 else 4)*j*p

/-- Upper coefficient and accumulated variation in integer units. -/
private def diskRec (p : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (1000000,0,0)
  | j+1 =>
    let old := diskRec p j
    (old.1*diskNumerator p j/(200*p)+1, old.2.1+old.1*diskWeight p j, old.2.2+(j+1)*old.1)

private def diskOK (p : ℕ) : Bool := decide ((diskRec p (p+1)).2.1 ≤ 90000*1000000*p ∧ (diskRec p (p+1)).2.2 ≤ 623*1000000)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem diskCertificate (p : ℕ) (h2 : 2≤p) (hp : p≤3) :
    (diskRec p (p+1)).2.1 ≤ 90000*1000000*p ∧ (diskRec p (p+1)).2.2 ≤ 623*1000000 := by
  have checked : (List.range 4).all (fun k => decide (k<2) || diskOK k) = true := by decide +kernel
  have hc := List.all_eq_true.mp checked p (List.mem_range.mpr (by omega))
  simpa [show ¬p<2 by omega,diskOK] using hc

/-- Variation of adjacent coefficients controls a polynomial throughout the closed disk. -/
private theorem variation_disk (p : ℕ) (c : ℕ → ℝ) (a : ℝ) (ha : 0≤a) (h0 : c 0=1)
    (hEnd : c (p+1)=0) (z : ℂ) (hz : ‖z‖≤1) :
    1 - (∑ j ∈ Finset.range (p+1), |c (j+1)-a*c j|) ≤
      (1+a)*‖∑ j ∈ Finset.range (p+1), (c j:ℂ)*z^j‖ := by
  let F := ∑ j ∈ Finset.range (p+1), (c j:ℂ)*z^j
  let d (j : ℕ) := c (j+1)-a*c j
  let E := ∑ j ∈ Finset.range (p+1), (d j:ℂ)*z^(j+1)
  have tel (k : ℕ) : (1-(a:ℂ)*z)*(∑ j ∈ Finset.range k, (c j:ℂ)*z^j) =
      1+(∑ j ∈ Finset.range k, (d j:ℂ)*z^(j+1))-(c k:ℂ)*z^k := by
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      simp only [Finset.sum_range_succ,mul_add,ih]
      dsimp [d]; push_cast; rw [pow_succ]; ring
  have hi : (1-(a:ℂ)*z)*F = 1+E := by simpa only [hEnd,Complex.ofReal_zero,zero_mul,sub_zero] using tel (p+1)
  have hE : ‖E‖ ≤ ∑ j ∈ Finset.range (p+1), |d j| := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
  have hG := norm_sub_le (1:ℂ) ((a:ℂ)*z)
  rw [norm_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg ha] at hG
  have hG' := mul_le_mul_of_nonneg_right (hG.trans (show 1+a*‖z‖ ≤ 1+a by linarith only [mul_le_of_le_one_right ha hz])) (norm_nonneg F)
  have heq : 1=(1-(a:ℂ)*z)*F-E := by rw [hi]; ring
  have hh := norm_sub_le ((1-(a:ℂ)*z)*F) E
  rw [←heq,norm_one,norm_mul] at hh
  change 1-(∑ j ∈ Finset.range (p+1), |d j|) ≤ (1+a)*‖F‖
  linarith only [hh,hE,hG']

private theorem cast_nat_dist (m k : ℕ) : (Nat.dist m k : ℝ) = |(m:ℝ)-k| := by
  rcases le_total k m with h|h
  · have hh : (k:ℝ)≤m := by exact_mod_cast h
    rw [Nat.dist_eq_sub_of_le_right h,Nat.cast_sub h,abs_of_nonneg (sub_nonneg.mpr hh)]
  · have hh : (m:ℝ)≤k := by exact_mod_cast h
    rw [Nat.dist_eq_sub_of_le h,Nat.cast_sub h,abs_of_nonpos (sub_nonpos.mpr hh)]
    ring
private theorem diskRatio_weight (p H j : ℕ) (h2 : 2≤p) (hp : p≤3) (hH : 295≤H) (hsize : p≤370 ∨ 50000≤H)
    (hj : j≤p) :
    100000*(p:ℝ)*|(diskNumerator p j:ℝ)/(200*p)*(((H:ℝ)+2)/((H:ℝ)+2+j))-(diskMultiplier p:ℝ)/200| ≤
      (diskWeight p j:ℝ) := by
  have pp : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
  let v := (diskNumerator p j:ℝ)/(200*p)
  let A := (diskMultiplier p:ℝ)/200
  let B := (H:ℝ)+2
  have hB : 0<B := by dsimp [B]; positivity
  have hjB : 0<B+j := by positivity
  have hv0 : 0≤v := by dsimp [v]; positivity
  have hv2 : v≤218/200 := by
    dsimp [v,diskNumerator]
    rw [div_le_iff₀ (by positivity)]
    push_cast
    linarith only [show ((p-j:ℕ):ℝ)≤p by exact_mod_cast Nat.sub_le p j,pp]
  have hvδ : |v*(B/(B+j))-v| ≤ ((if p≤370 then 370 else 4:ℕ):ℝ)*j/100000 := by
    have hr : B/(B+j)≤1 := (div_le_one hjB).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) j])
    rw [abs_of_nonpos (sub_nonpos.mpr (mul_le_of_le_one_right hv0 hr))]
    have he : -(v*(B/(B+j))-v) = v*j/(B+j) := by field_simp; ring
    rw [he,div_le_iff₀ hjB]
    have hupper := mul_le_mul_of_nonneg_right hv2 (Nat.cast_nonneg (α:=ℝ) j)
    dsimp only [B]
    by_cases hh : p≤370
    · simp only [if_pos hh,Nat.cast_ofNat]
      have hlarge : (295:ℝ)≤H := by exact_mod_cast hH
      nlinarith only [hupper,mul_le_mul_of_nonneg_right hlarge (Nat.cast_nonneg (α:=ℝ) j),sq_nonneg (j:ℝ),Nat.cast_nonneg (α:=ℝ) j]
    · simp only [if_neg hh,Nat.cast_ofNat]
      have hlarge : (50000:ℝ)≤H := by exact_mod_cast hsize.resolve_left hh
      nlinarith only [hupper,mul_le_mul_of_nonneg_right hlarge (Nat.cast_nonneg (α:=ℝ) j),sq_nonneg (j:ℝ),Nat.cast_nonneg (α:=ℝ) j]
  have hdist : |v-A| = (Nat.dist (diskNumerator p j) (diskMultiplier p*p):ℝ)/(200*p) := by
    rw [cast_nat_dist,Nat.cast_mul]
    have h : v-A = ((diskNumerator p j:ℝ)-(diskMultiplier p:ℝ)*p)/(200*p) := by
      dsimp [v,A]; field_simp
    rw [h,abs_div,abs_of_pos (by positivity : (0:ℝ)<200*p)]
  have hd := abs_sub_le (v*(B/(B+j))) v A
  rw [hdist] at hd
  have hbound := mul_le_mul_of_nonneg_left (hd.trans (add_le_add hvδ le_rfl)) (by positivity : 0≤100000*(p:ℝ))
  change 100000*(p:ℝ)*|v*(B/(B+j))-A| ≤ _
  apply hbound.trans
  dsimp [diskWeight]
  push_cast
  exact le_of_eq (by field_simp; ring)

/-- Uniform first-row clearance on a one-and-a-half percent enlarged collision disk. -/
theorem endpointBeta_disk_packet400_refined {H p : ℕ} (hH : 295≤H) (hsize : p≤370 ∨ 50000≤H) (h2 : 2≤p) (hp : p≤3)
    (u : ℂ) (hu : ‖u‖ ≤ ((H:ℝ)+2)/(p:ℝ)*(218/200)) :
    1/20 ≤ ‖endpointBetaRow H p 0 u‖ ∧
    (∀ j, j+1≤H → ‖endpointBetaRow H p (j+1) u‖ ≤ 623*((p:ℝ)+1)^j) ∧
    (∀ δ : ℝ, 0<δ → ‖u‖/(((H:ℝ)+2)/(p:ℝ)*(218/200))+δ≤1 →
      ∀ k, k≤H → δ^k*‖endpointBetaRow H p k u‖ ≤ (1+27/8*k)*‖endpointBetaRow H p 0 u‖) := by
  let S := ((H:ℝ)+2)/(p:ℝ)*(218/200)
  let c (j : ℕ) := (p.descFactorial j:ℝ)*S^j/((H+2).ascFactorial j:ℝ)
  let A := (diskMultiplier p:ℝ)/200
  let z := -u/(S:ℂ)
  let R (j : ℕ) := (diskNumerator p j:ℝ)/(200*p)*(((H:ℝ)+2)/((H:ℝ)+2+j))
  have pp : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
  have hS : 0<S := by dsimp [S]; positivity
  have h0 : c 0 = 1 := by simp [c]
  have hEnd : c (p+1)=0 := by simp [c]
  have hc (j : ℕ) : 0≤c j := by dsimp [c]; positivity
  have hA : 0≤A := by dsimp [A]; positivity
  have hA1 : A≤1 := (div_le_one (by norm_num)).mpr (by exact_mod_cast min_le_left 200 (diskAlphas[p]?.getD 200))
  have hz : ‖z‖≤1 := by
    rw [show z=-u/(S:ℂ) by rfl,norm_div,norm_neg,Complex.norm_real,Real.norm_of_nonneg hS.le,div_le_one hS]
    exact hu
  have hf : endpointBetaRow H p 0 u =
      ∑ j ∈ Finset.range (p+1), (c j:ℂ)*z^j := by
    apply Finset.sum_congr rfl
    intro j _
    rw [betaRadialCoeff_rising _ _ _ _ (Nat.zero_le _)]
    simp only [Nat.zero_add,Nat.one_ascFactorial,c,Nat.descFactorial_eq_factorial_mul_choose,z,div_pow]
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hS.ne']
  have hs (j : ℕ) : c (j+1) = R j*c j := by
    simp only [c,S,R,diskNumerator,Nat.descFactorial_succ,Nat.ascFactorial_succ,pow_succ,Nat.cast_mul]
    push_cast
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have hm (j : ℕ) : 1000000*c j ≤ ((diskRec p j).1:ℝ) := by
    induction j with
    | zero => norm_num [h0,diskRec]
    | succ j ih =>
      have hB : ((H:ℝ)+2)/((H:ℝ)+2+j) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) j])
      have hr : R j ≤ (diskNumerator p j:ℝ)/(200*p) := mul_le_of_le_one_right (by positivity) hB
      have hnat := (Nat.lt_mul_div_succ ((diskRec p j).1*diskNumerator p j) (by omega : 0<200*p)).le
      have hcast : ((diskRec p j).1:ℝ)*(diskNumerator p j:ℝ) ≤ (200*p)*((diskRec p (j+1)).1:ℝ) := by
        exact_mod_cast hnat
      rw [hs]
      calc
        _ = (1000000*c j)*R j := by ring
        _ ≤ ((diskRec p j).1:ℝ)*((diskNumerator p j:ℝ)/(200*p)) :=
          mul_le_mul ih hr (by dsimp [R]; positivity) (by positivity)
        _ ≤ _ := by rw [←mul_div_assoc,div_le_iff₀ (by positivity)]; linarith only [hcast]
  have hv (j : ℕ) (hj : j≤p) :
      (1000000*(100000*(p:ℝ)))*|c (j+1)-A*c j| ≤ ((diskRec p j).1:ℝ)*(diskWeight p j:ℝ) := by
    rw [hs,←sub_mul,abs_mul,abs_of_nonneg (hc j)]
    calc
      _ = (1000000*c j)*((100000*(p:ℝ))*|R j-A|) := by ring
      _ ≤ _ := mul_le_mul (hm j) (diskRatio_weight p H j h2 hp hH hsize hj) (by positivity) (by positivity)
  have ht (k : ℕ) (hk : k≤p+1) :
      (1000000*(100000*(p:ℝ)))*(∑ j ∈ Finset.range k, |c (j+1)-A*c j|) ≤ ((diskRec p k).2.1:ℝ) := by
    induction k with
    | zero => simp [diskRec]
    | succ k ih =>
      rw [Finset.sum_range_succ,mul_add]
      simpa only [diskRec,Nat.cast_add,Nat.cast_mul] using add_le_add (ih (by omega)) (hv k (by omega))
  have hd : ((diskRec p (p+1)).2.1:ℝ) ≤ 90000*1000000*p := by exact_mod_cast (diskCertificate p h2 hp).1
  have hvar : (∑ j ∈ Finset.range (p+1), |c (j+1)-A*c j|) ≤ 90/100 := by
    apply (mul_le_mul_iff_right₀ (show 0<1000000*(100000*(p:ℝ)) by positivity)).mp
    linarith only [ht (p+1) le_rfl,hd]
  have hlow := variation_disk p c A hA h0 hEnd z hz
  rw [←hf] at hlow
  have hm2 := mul_le_mul_of_nonneg_right (add_le_add_left hA1 1) (norm_nonneg (endpointBetaRow H p 0 u))
  constructor
  · nlinarith only [hlow,hvar,hm2]
  constructor
  swap
  · intro δ hδ hd k hk
    have hrow (l : ℕ) (hl : l≤H) : endpointBetaRow H p l u = betaShiftRow p c z l := by
      apply Finset.sum_congr rfl
      intro j _
      have he : p.choose j*(l+1).ascFactorial j = p.descFactorial j*(j+l).choose l := by
        rw [Nat.ascFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
          Nat.add_comm l j, Nat.choose_symm_add (a:=j) (b:=l)]
        ring
      rw [betaRadialCoeff_rising _ _ _ _ hl]
      simp only [c,z,div_pow]
      push_cast
      have heC : (p.choose j:ℂ)*((l+1).ascFactorial j:ℂ) = (p.descFactorial j:ℂ)*((j+l).choose l:ℂ) := by exact_mod_cast he
      field_simp [Complex.ofReal_ne_zero.mpr hS.ne']
      linear_combination ((-u)^j/((H+2).ascFactorial j:ℂ))*heC
    rw [hrow k hk,hrow 0 (Nat.zero_le _)]
    apply betaShiftRow_relative_refined p c A hA hA1 h0 hEnd (by linarith only [hvar]) z hδ _ k
    dsimp only [z]
    rw [norm_div,norm_neg,Complex.norm_real,Real.norm_of_nonneg hS.le]
    exact hd
  intro l hl
  have hsum (k : ℕ) :
      1000000*(∑ j ∈ Finset.range k,((j:ℝ)+1)*c j) ≤ ((diskRec p k).2.2:ℝ) := by
    induction k with
    | zero => simp [diskRec]
    | succ k ih =>
      rw [Finset.sum_range_succ,mul_add]
      have h := mul_le_mul_of_nonneg_left (hm k) (show (0:ℝ)≤k+1 by positivity)
      simp only [diskRec,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
      linarith only [ih,h]
  have hM : (∑ j ∈ Finset.range (p+1),((j:ℝ)+1)*c j) ≤ 623 := by
    have htop : ((diskRec p (p+1)).2.2:ℝ) ≤ 623*1000000 := by exact_mod_cast (diskCertificate p h2 hp).2
    linarith only [hsum (p+1),htop]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j ∈ Finset.range (p+1), ((p:ℝ)+1)^l*(((j:ℝ)+1)*c j) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjp : j≤p := by simpa using hj
      have he : p.choose j*((l+1)+1).ascFactorial j = p.descFactorial j*(j+(l+1)).choose (l+1) := by
        rw [Nat.ascFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
          Nat.add_comm (l+1) j, Nat.choose_symm_add (a:=j) (b:=l+1)]
        ring
      have hb : (j+(l+1)).choose (l+1) ≤ (j+1)*(p+1)^l := by
        apply (Nat.choose_add_le_add_one_pow j (l+1)).trans
        rw [pow_succ,Nat.mul_comm]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      have hcoef : (p.choose j:ℝ)*(((l+1)+1).ascFactorial j:ℝ) ≤
          (p.descFactorial j:ℝ)*(((j:ℝ)+1)*((p:ℝ)+1)^l) := by
        exact_mod_cast he.trans_le (Nat.mul_le_mul_left _ hb)
      have hD : 0 < ((H+2).ascFactorial j:ℝ) := by exact_mod_cast Nat.ascFactorial_pos H.succ j
      rw [betaRadialCoeff_rising _ _ _ _ hl,norm_mul,norm_pow,norm_neg]
      push_cast; simp only [norm_div,norm_mul,Complex.norm_natCast]
      rw [div_mul_eq_mul_div,div_le_iff₀ hD]
      apply (mul_le_mul hcoef (pow_le_pow_left₀ (norm_nonneg _) (show ‖u‖≤S from hu) j)
        (by positivity) (by positivity)).trans
      dsimp only [c]
      field_simp
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← Finset.mul_sum,mul_comm (623:ℝ)]
      exact mul_le_mul_of_nonneg_left hM (by positivity)



end Borcea.LowRatioDisk