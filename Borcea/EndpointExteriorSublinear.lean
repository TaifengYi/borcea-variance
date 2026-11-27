import Borcea.EndpointExteriorLeading
import Borcea.EndpointExteriorBetaTail

namespace Borcea

theorem endpointBeta_small_leading {H p : ℕ} (hp : p ≤ 1) (u : ℂ)
    (hu : ‖u‖ ≤ ((H:ℝ)+2)/2) : 1/2 ≤ ‖endpointBetaRow H p 0 u‖ := by
  have hH : 0<(H:ℝ)+2 := by positivity
  interval_cases p
  · norm_num [endpointBetaRow,Finset.sum_range_succ,betaRadialCoeff_rising]
  · have he : endpointBetaRow H 1 0 u = 1-u/((H:ℂ)+2) := by
      norm_num [endpointBetaRow,Finset.sum_range_succ,betaRadialCoeff_rising,Nat.ascFactorial]
      ring
    have h := norm_add_le (1-u/((H:ℂ)+2)) (u/((H:ℂ)+2))
    rw [sub_add_cancel,norm_one,norm_div,show ‖(H:ℂ)+2‖=(H:ℝ)+2 by simpa using Complex.norm_natCast (H+2)] at h
    have hh : ‖u‖/((H:ℝ)+2) ≤ 1/2 := (div_le_iff₀ hH).mpr (by linarith)
    rw [he]; linarith

/-- Integer offset for the explicit macroscopic beta exclusion at collision count P. -/
def endpointExteriorOffset (P : ℕ) : ℕ :=
  let B := (∑ p ∈ Finset.range (P+1), ∑ j ∈ Finset.range (p+1), p.choose j*j.factorial)+1
  let T := 256*(P+1)*2^P*B
  (T+1000)*(1000*(P+1)^4)

/-- Every fixed positive fraction of the degree is excluded in the exterior
once the degree is large enough. -/
theorem endpoint_radius_sublinear (P : ℕ) (hP : 2 ≤ P) :
    ∀ {n : ℕ}, 300 ≤ n → ∀ {z : Fin n → ℂ} {i : Fin n} {a : ℝ},
      EndpointViolation z i a → a < (n:ℝ)/((P:ℝ)+1)+(endpointExteriorOffset P:ℝ) := by
  let D (p : ℕ) := ∑ j ∈ Finset.range (p+1), (p.choose j:ℝ)*(j.factorial:ℝ)
  let B := (∑ p ∈ Finset.range (P+1),D p)+1
  let K : ℝ := P+1
  let T := 256*K*(2:ℝ)^P*B
  let A := (T+1000)*(1000*K^4)
  have hd (p : ℕ) : 0≤D p := by dsimp [D]; positivity
  have hB : 1≤B := by dsimp [B]; linarith only [Finset.sum_nonneg (s:=Finset.range (P+1)) (fun p _ => hd p)]
  have hK : 3≤K := by dsimp [K]; exact_mod_cast (show 3≤P+1 by omega)
  have hPow : (1:ℝ)≤2^P := one_le_pow₀ (by norm_num)
  have hT : 256*K≤T := by
    dsimp [T]; calc
      _ ≤ 256*K*(2:ℝ)^P := le_mul_of_one_le_right (by linarith) hPow
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hB
  have hT0 : 0<T := by linarith
  have hKpow : K≤K^4 := by simpa using pow_le_pow_right₀ (by linarith : 1≤K) (by decide : 1≤4)
  have hA : T+1000 ≤ A := by
    dsimp [A]; exact le_mul_of_one_le_right (by linarith) (by linarith)
  have hoff : (endpointExteriorOffset P:ℝ)=A := by
    simp [endpointExteriorOffset,A,T,K,B,D,Nat.cast_sum]
  intro n hn z i a V
  rw [hoff]
  by_contra! ha
  have hsmall := (V.radius_lt_three_sevenths (by omega)).1
  have hapos : a ≥ A := by
    exact le_trans (le_add_of_nonneg_left (div_nonneg (Nat.cast_nonneg _) (by positivity))) ha
  obtain ⟨H,p,b,u,hcard,hu,hbudget,habs⟩ := V.betaWitness (by omega) (T:=T) hT0
  have hbc : 0 ≤ ∑ j, ‖b j‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hbcT := mul_nonneg hT0.le hbc
  have hcR : (H:ℝ)+p+1=n := by exact_mod_cast hcard
  have hp : p≤P := by
    by_contra! hp
    have hk : K ≤ p := by dsimp [K]; exact_mod_cast (show P+1≤p by omega)
    have hx := mul_le_mul_of_nonneg_right hk (show 0≤a-T by linarith)
    change (n:ℝ)/K+A≤a at ha
    have hh := (div_le_iff₀ (show 0<K by linarith)).mp (show (n:ℝ)/K≤a-T by linarith)
    nlinarith only [hx,hbudget,hbcT,hh]
  have hpK : (p:ℝ)≤K := by dsimp [K]; exact_mod_cast (show p≤P+1 by omega)
  have pp := Nat.cast_nonneg (α:=ℝ) p
  have hH : 0<(H:ℝ) := by linarith only [hsmall,hapos,hA,hT,hK,hpK,hcR]
  have hNH : (n:ℝ)≤2*H := by linarith only [hsmall,hapos,hA,hT,hK,hpK,hcR]
  have hUH : ‖u‖ ≤ ((H:ℝ)+2)/2 := by linarith only [hu,hsmall,hNH,hcR,hpK,hapos,hA,hT,hK]
  have hcost : (∑ j, ‖b j‖)/(H:ℝ) ≤ 2/T := by
    rw [div_le_div_iff₀ hH hT0]
    nlinarith only [hbudget,hNH,mul_nonneg pp (show 0≤a-T by linarith)]
  have hb := mul_le_mul hcost (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hp)
    (by positivity : (0:ℝ)≤2^p) (by positivity : (0:ℝ)≤2/T)
  let x := 2/T*(2:ℝ)^P
  have hx : x=1/(128*K*B) := by dsimp [x,T]; field_simp; norm_num
  have hx1 : x≤1/2 := by
    rw [hx]; apply one_div_le_one_div_of_le (by norm_num); nlinarith only [mul_le_mul_of_nonneg_left hB (show 0≤K by linarith),hK]
  have htail := endpointBeta_tail_bound b (by linarith only [hUH,hH] : ‖u‖≤(H:ℝ)+2) (p:=p) (x:=x) hb hx1
  have hDB : D p≤B := by
    have h := Finset.single_le_sum (fun q (_ : q ∈ Finset.range (P+1)) => hd q) (Finset.mem_range.mpr (show p<P+1 by omega))
    dsimp [B]; linarith only [h]
  have htiny : 2*x*D p≤1/(64*K) := by
    apply (mul_le_mul_of_nonneg_left hDB (by dsimp [x]; positivity : 0≤2*x)).trans
    rw [hx]; apply le_of_eq; field_simp; norm_num
  have hLead : 1/(16*K)≤‖endpointBetaRow H p 0 u‖ := by
    by_cases hp2 : 2≤p
    · have hp0 : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
      have hP2 : (p:ℝ)^2 ≤ K^2 := pow_le_pow_left₀ pp hpK 2
      have hPK : (p:ℝ)*(1+T)≤K*(1+T) := mul_le_mul_of_nonneg_right hpK (by linarith)
      have hHK : 100*(K^2)*(K*(1+T)) ≤ (H:ℝ)+2 := by
        dsimp [A] at hapos
        have hK3 : K^3 ≤ K^4 := pow_le_pow_right₀ (by linarith) (by decide)
        nlinarith only [hsmall,hcR,hpK,hapos,hK3,
          mul_le_mul_of_nonneg_right hK3 hT0.le,hKpow,hK]
      have hh : (p:ℝ)*(1+T) ≤ ((H:ℝ)+2)/(100*(p:ℝ)^2) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith only [hHK,mul_le_mul hPK hP2 (sq_nonneg (p:ℝ)) (by positivity : 0≤K*(1+T))]
      apply (one_div_le_one_div_of_le (by positivity) (show 16*(p:ℝ) ≤ 16*K by linarith)).trans
      apply endpointBeta_leading_lower H p hp2
      apply (mul_le_mul_iff_left₀ hp0).mp
      have he : (((H:ℝ)+2)/(p:ℝ)*(1+1/(100*(p:ℝ)^2)))*(p:ℝ) =
          (H:ℝ)+2+((H:ℝ)+2)/(100*(p:ℝ)^2) := by field_simp
      rw [he]; nlinarith only [hbudget,hbcT,hcR,hh,mul_le_mul_of_nonneg_left hu pp]
    · apply le_trans _ (endpointBeta_small_leading (by omega : p≤1) u hUH)
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hex : Real.exp (1-a)≤1/(64*K) := by
    rw [show 1-a = -(a-1) by ring,Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp (a-1)])
  rw [Finset.sum_range_succ',show betaSymmetric b 0/(H.choose 0:ℂ)=1 by simp [betaSymmetric],one_mul] at habs
  let tail := ∑ j ∈ Finset.range H, betaSymmetric b (j+1)/(H.choose (j+1):ℂ)*endpointBetaRow H p (j+1) u
  change ‖tail+endpointBetaRow H p 0 u‖≤_ at habs
  have hdiff := norm_sub_le (tail+endpointBetaRow H p 0 u) tail
  rw [add_sub_cancel_left] at hdiff
  change ‖tail‖≤2*x*D p at htail
  have hh : 1/(16*K) > 1/(64*K)+1/(64*K) := by field_simp; linarith
  linarith

end Borcea
