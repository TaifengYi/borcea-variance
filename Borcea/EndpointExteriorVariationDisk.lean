import Borcea.EndpointExteriorLeading
import Mathlib.Data.Nat.Dist

namespace Borcea.ExteriorVariationDisk

def diskMultiplier (p : ℕ) : ℕ := 5*(200-100/(p.sqrt+1))

private def diskNumerator (p j : ℕ) : ℕ := 1017*(p-j)

private def diskWeight (p j : ℕ) : ℕ :=
  max (100*Nat.dist (diskNumerator p j) (diskMultiplier p*p))
    (Nat.dist (100*diskNumerator p j) (100*(diskMultiplier p*p)+21*j*p))

/-- Upper coefficient and accumulated variation in integer units. -/
private def diskRec (p : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1000000,0)
  | j+1 =>
    let old := diskRec p j
    (old.1*diskNumerator p j/(1000*p)+1,old.2+old.1*diskWeight p j)

private def diskOK (p : ℕ) : Bool := decide ((diskRec p (p+1)).2 ≤ 98000*1000000*p)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem diskCertificate (p : ℕ) (h2 : 2≤p) (hp : p≤349) :
    (diskRec p (p+1)).2 ≤ 98000*1000000*p := by
  have checked : (List.range 350).all (fun k => decide (k<2) || diskOK k) = true := by decide +kernel
  have hc := List.all_eq_true.mp checked p (List.mem_range.mpr (by omega))
  simpa [show ¬p<2 by omega,diskOK] using hc

/-- Variation of adjacent coefficients controls a polynomial throughout the closed disk. -/
private theorem variation_disk (p : ℕ) (c : ℕ → ℝ) (a : ℝ) (h0 : c 0=1)
    (hEnd : c (p+1)=0) (z : ℂ) (hz : ‖z‖≤1) :
    ‖(1-(a:ℂ)*z)*(∑ j ∈ Finset.range (p+1), (c j:ℂ)*z^j)-1‖ ≤
      ∑ j ∈ Finset.range (p+1), |c (j+1)-a*c j| := by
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
  change ‖(1-(a:ℂ)*z)*F-1‖≤_
  rw [hi,add_sub_cancel_left]
  exact hE

private theorem cast_nat_dist (m k : ℕ) : (Nat.dist m k : ℝ) = |(m:ℝ)-k| := by
  rcases le_total k m with h|h
  · have hh : (k:ℝ)≤m := by exact_mod_cast h
    rw [Nat.dist_eq_sub_of_le_right h,Nat.cast_sub h,abs_of_nonneg (sub_nonneg.mpr hh)]
  · have hh : (m:ℝ)≤k := by exact_mod_cast h
    rw [Nat.dist_eq_sub_of_le h,Nat.cast_sub h,abs_of_nonpos (sub_nonpos.mpr hh)]
    ring
private theorem diskRatio_weight (p H j : ℕ) (h2 : 2≤p) (hH : 5000≤H)
    (hj : j≤p) :
    100000*(p:ℝ)*|(diskNumerator p j:ℝ)/(1000*p)*(((H:ℝ)+2)/((H:ℝ)+2+j))-(diskMultiplier p:ℝ)/1000| ≤
      (diskWeight p j:ℝ) := by
  have pp : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
  let v := (diskNumerator p j:ℝ)/(1000*p)
  let A := (diskMultiplier p:ℝ)/1000
  let B := (H:ℝ)+2
  have hB : 0<B := by dsimp [B]; positivity
  have hjB : 0<B+j := by positivity
  have hv0 : 0≤v := by dsimp [v]; positivity
  have hv2 : v≤1017/1000 := by
    dsimp [v,diskNumerator]
    rw [div_le_iff₀ (by positivity)]
    push_cast
    linarith only [show ((p-j:ℕ):ℝ)≤p by exact_mod_cast Nat.sub_le p j,pp]
  have hvδ : |v*(B/(B+j))-v| ≤ 21*j/100000 := by
    have hr : B/(B+j)≤1 := (div_le_one hjB).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) j])
    rw [abs_of_nonpos (sub_nonpos.mpr (mul_le_of_le_one_right hv0 hr))]
    have he : -(v*(B/(B+j))-v) = v*j/(B+j) := by field_simp; ring
    rw [he,div_le_iff₀ hjB]
    have hupper := mul_le_mul_of_nonneg_right hv2 (Nat.cast_nonneg (α:=ℝ) j)
    dsimp only [B]
    have hlarge : (5000:ℝ)≤H := by exact_mod_cast hH
    nlinarith only [hupper,mul_le_mul_of_nonneg_right hlarge (Nat.cast_nonneg (α:=ℝ) j),sq_nonneg (j:ℝ),Nat.cast_nonneg (α:=ℝ) j]
  have hdist : |v-A| = (Nat.dist (diskNumerator p j) (diskMultiplier p*p):ℝ)/(1000*p) := by
    rw [cast_nat_dist,Nat.cast_mul]
    have h : v-A = ((diskNumerator p j:ℝ)-(diskMultiplier p:ℝ)*p)/(1000*p) := by
      dsimp [v,A]; field_simp
    rw [h,abs_div,abs_of_pos (by positivity : (0:ℝ)<1000*p)]
  let t := v*(B/(B+j))-A
  have hz : 0≤100000*(p:ℝ) := by positivity
  have hu : t ≤ v-A := by
    dsimp [t]
    have hr : B/(B+j)≤1 := (div_le_one hjB).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) j])
    linarith only [mul_le_of_le_one_right hv0 hr]
  have hl : A-v-21*j/100000 ≤ -t := by
    dsimp [t]; linarith only [le_abs_self (v*(B/(B+j))-v),hvδ]
  have hl' : -t ≤ A-v+21*j/100000 := by
    dsimp [t]; linarith only [neg_le_abs (v*(B/(B+j))-v),hvδ]
  change 100000*(p:ℝ)*|t| ≤ _
  rw [←abs_of_nonneg hz,←abs_mul]
  apply abs_le.mpr
  constructor
  · have h := mul_le_mul_of_nonneg_left hl' hz
    have hident : (100000*(p:ℝ))*(A-v+21*j/100000) =
        (100*((diskMultiplier p:ℝ)*(p:ℝ))+21*j*p)-100*(diskNumerator p j:ℝ) := by
      dsimp [v,A]; field_simp; ring
    rw [hident] at h
    have hD := neg_le_abs (100*(diskNumerator p j:ℝ) - (100*((diskMultiplier p:ℝ)*(p:ℝ))+21*j*p))
    have hmax : (Nat.dist (100*diskNumerator p j) (100*(diskMultiplier p*p)+21*j*p):ℝ) ≤ (diskWeight p j:ℝ) := by
      exact_mod_cast le_max_right _ _
    rw [cast_nat_dist] at hmax
    push_cast at hmax
    nlinarith only [h,hD,hmax]
  · have h := mul_le_mul_of_nonneg_left (hu.trans (le_abs_self _)) hz
    rw [hdist] at h
    have he : 100000*(p:ℝ)*((Nat.dist (diskNumerator p j) (diskMultiplier p*p):ℝ)/(1000*p)) =
        (100:ℝ)*(Nat.dist (diskNumerator p j) (diskMultiplier p*p):ℝ) := by field_simp; ring
    rw [he] at h
    exact h.trans (by exact_mod_cast (le_max_left _ _ : 100*Nat.dist (diskNumerator p j) (diskMultiplier p*p) ≤ diskWeight p j))

/-- The 350-count fallback symbol certificate. -/
theorem symbol_norm {H p : ℕ} (hH : 5000≤H) (h2 : 2≤p) (hp : p≤349)
    (u : ℂ) (hu : ‖u‖≤((H:ℝ)+2)/(p:ℝ)*(1017/1000)) :
    ‖(1-((diskMultiplier p:ℝ)/1000:ℝ)*(-u/((((H:ℝ)+2)/(p:ℝ)*(1017/1000):ℝ):ℂ)))*
      endpointBetaRow H p 0 u-1‖ ≤ 98/100 := by
  let S := ((H:ℝ)+2)/(p:ℝ)*(1017/1000)
  let c (j : ℕ) := (p.descFactorial j:ℝ)*S^j/((H+2).ascFactorial j:ℝ)
  let A := (diskMultiplier p:ℝ)/1000
  let z := -u/(S:ℂ)
  let R (j : ℕ) := (diskNumerator p j:ℝ)/(1000*p)*(((H:ℝ)+2)/((H:ℝ)+2+j))
  have pp : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
  have hS : 0<S := by dsimp [S]; positivity
  have h0 : c 0 = 1 := by simp [c]
  have hEnd : c (p+1)=0 := by simp [c]
  have hc (j : ℕ) : 0≤c j := by dsimp [c]; positivity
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
      have hr : R j ≤ (diskNumerator p j:ℝ)/(1000*p) := mul_le_of_le_one_right (by positivity) hB
      have hnat := (Nat.lt_mul_div_succ ((diskRec p j).1*diskNumerator p j) (by omega : 0<1000*p)).le
      have hcast : ((diskRec p j).1:ℝ)*(diskNumerator p j:ℝ) ≤ (1000*p)*((diskRec p (j+1)).1:ℝ) := by
        exact_mod_cast hnat
      rw [hs]
      calc
        _ = (1000000*c j)*R j := by ring
        _ ≤ ((diskRec p j).1:ℝ)*((diskNumerator p j:ℝ)/(1000*p)) :=
          mul_le_mul ih hr (by dsimp [R]; positivity) (by positivity)
        _ ≤ _ := by rw [←mul_div_assoc,div_le_iff₀ (by positivity)]; linarith only [hcast]
  have hv (j : ℕ) (hj : j≤p) :
      (1000000*(100000*(p:ℝ)))*|c (j+1)-A*c j| ≤ ((diskRec p j).1:ℝ)*(diskWeight p j:ℝ) := by
    rw [hs,←sub_mul,abs_mul,abs_of_nonneg (hc j)]
    calc
      _ = (1000000*c j)*((100000*(p:ℝ))*|R j-A|) := by ring
      _ ≤ _ := mul_le_mul (hm j) (diskRatio_weight p H j h2 hH hj) (by positivity) (by positivity)
  have ht (k : ℕ) (hk : k≤p+1) :
      (1000000*(100000*(p:ℝ)))*(∑ j ∈ Finset.range k, |c (j+1)-A*c j|) ≤ ((diskRec p k).2:ℝ) := by
    induction k with
    | zero => simp [diskRec]
    | succ k ih =>
      rw [Finset.sum_range_succ,mul_add]
      simpa only [diskRec,Nat.cast_add,Nat.cast_mul] using add_le_add (ih (by omega)) (hv k (by omega))
  have hd : ((diskRec p (p+1)).2:ℝ) ≤ 98000*1000000*p := by exact_mod_cast (diskCertificate p h2 hp)
  have hvar : (∑ j ∈ Finset.range (p+1), |c (j+1)-A*c j|) ≤ 98/100 := by
    apply (mul_le_mul_iff_right₀ (show 0<1000000*(100000*(p:ℝ)) by positivity)).mp
    linarith only [ht (p+1) le_rfl,hd]
  change ‖(1-(A:ℂ)*z)*(endpointBetaRow H p 0 u)-1‖ ≤ 98/100
  rw [hf]
  exact (variation_disk p c A h0 hEnd z hz).trans hvar

end Borcea.ExteriorVariationDisk
