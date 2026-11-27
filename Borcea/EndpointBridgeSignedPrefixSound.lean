import Borcea.EndpointBridgeSignedPrefix
import Borcea.EndpointBridgeSignedPrefixGrid
import Borcea.EndpointTenthFockProduct

namespace Borcea.CompactFock.SignedPrefix
open BorceaVariance MeasureTheory Set FiniteCells QuarticEndpoint.I

private theorem phase_sound {A : ℚ} {R T : Interval} {r t I : ℝ}
    (hr : R.Contains r) (ht : T.Contains t) (ht0 : 0≤t)
    (hi : I≤1) (hc : I≤2*(1+(A:ℝ))*r) :
    (phase A R T:ℝ) ≤ r*t+(492/1000-I)*t^2-t^3/22 := by
  have h1 := (add_mem (mul_mem hr ht) (mul_mem (pt_mem (-508/1000)) (sq_mem ht))).1
  have h2 := (add_mem (mul_mem (mul_mem hr ht) (sub_mem (pt_mem 1)
    (mul_mem (pt_mem (2*(1+A))) ht))) (mul_mem (pt_mem (492/1000)) (sq_mem ht))).1
  simp only [Rat.cast_div,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_add,Rat.cast_mul,Rat.cast_one] at h1 h2
  simp only [phase,Rat.cast_sub,Rat.cast_max,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat]
  have hs := sq_nonneg t
  have hp := pow_le_pow_left₀ ht0 ht.2 3
  rw [sub_le_iff_le_add]
  exact max_le (by nlinarith only [h1,mul_le_mul_of_nonneg_right hi hs,hp])
    (by nlinarith only [h2,mul_le_mul_of_nonneg_right hc hs,hp])

theorem exclude {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {A : ℚ} (h0 : 1/10≤a) (ha : a≤A) (hA : (A:ℝ)≤3/25)
    {X R : Interval} {n j : ℕ} {k : ℚ}
    (hX : X.Contains ((m:ℝ)*a^2)) (hR : R.Contains ((mean (reciprocalFamily a ζ)).re/a))
    (valid : Valid A X R n j k) : False := by
  obtain ⟨hx,hr,hn,hj,hk,hD,hE,hcost⟩ := valid
  let q := reciprocalFamily a ζ
  let μ := mean q
  let M := (m:ℝ)*a^2
  let r := μ.re/a
  let J := ∑i,(q i).im^2
  let I := J/(m:ℝ)
  let P (i : ℕ) : ℝ := node n i
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hn' (i : ℕ) : P i=(i:ℝ)/(n:ℝ) := by simp [P,node]
  have hp := v.radius_pos
  have hm0 : 0<m := by omega
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm0
  have hmX : 0<M := mul_pos hmR (sq_pos_of_pos hp)
  have hAP : 0<(A:ℝ) := hp.trans_le ha
  have hxp : 0<(X.lo:ℝ) := Rat.cast_pos.mpr hx
  have hXU : 0<(X.hi:ℝ) := hmX.trans_le hX.2
  have hr0 : 0≤r := (Rat.cast_nonneg.mpr hr.le).trans hR.1
  have hq (k : Fin m) : ‖q k‖≤1 := by
    have hz : ζ k∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    change ‖((a:ℂ)-ζ k)⁻¹‖≤1; rw [norm_inv]
    exact inv_le_one_of_one_le₀ (by simpa only [v.mark_eq,dist_eq_norm] using (v.outside _ (Polynomial.isRoot_of_mem_roots hz)).le)
  have hI : I≤1 := by
    apply (div_le_one hmR).mpr
    have H : ∀i, (q i).im^2≤1 := by
      intro i
      have h := (Complex.abs_im_le_norm (q i)).trans (hq i)
      simpa using pow_le_pow_left₀ (abs_nonneg _) h 2
    simpa [J] using Finset.sum_le_sum (s:=Finset.univ) (fun i _=>H i)
  have hI' : I≤2*(1+(A:ℝ))*r := by
    obtain ⟨_,_,_,h,_,_,_⟩ := v.gaussian_reciprocal_moments hm0 ζ hζ
    rw [Complex.re_sum] at h
    change a*J≤2*(1+a)*(∑i,(q i).re) at h
    have hr' : (m:ℝ)*a*r=∑i,(q i).re := by
      change (m:ℝ)*a*((((∑i,(q i).re)/(m:ℝ))/a))=_
      field_simp
    have h' : I≤2*(1+a)*r := by
      apply (div_le_iff₀ hmR).mpr
      apply (mul_le_mul_iff_right₀ hp).mp
      rw [←hr'] at h
      nlinarith only [h]
    exact h'.trans (by nlinarith only [mul_le_mul_of_nonneg_right ha hr0])
  have hiBox : (⟨-(imaginary A X R),imaginary A X R⟩ : Interval).Contains (μ.im/a) := by
    have h := v.moderate_fifteen_imaginary hm h0 (by linarith) ζ hζ
    change |μ.im|/a≤I+29/50-4/5/M at h
    have hii : I≤(angular A R:ℝ) := by
      simp only [angular,Rat.cast_min,Rat.cast_one,Rat.cast_mul,Rat.cast_add,Rat.cast_ofNat]
      exact le_min hI (hI'.trans (mul_le_mul_of_nonneg_left hR.2 (by positivity)))
    have hs := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤4/5) hmX hX.2
    have haI : |μ.im/a|≤(imaginary A X R:ℝ) := by
      rw [abs_div,abs_of_pos hp]
      simp only [imaginary,Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat]
      linarith only [h,hii,hs]
    simpa only [Interval.Contains,Rat.cast_neg] using abs_le.mp haI
  have hN : (X.lo/A^2:ℚ)>0 := div_pos hx (sq_pos_of_pos (Rat.cast_pos.mp hAP))
  have hN' : ((X.lo/A^2:ℚ):ℝ)≤(m:ℝ)+1 := by
    push_cast
    apply le_trans ((div_le_iff₀ (sq_pos_of_pos hAP)).mpr
      (hX.1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le ha 2) hmR.le)))
    linarith
  have hnode0 (i : ℕ) : 0≤P i := by rw [hn'];positivity
  have hnode1 (i : ℕ) (hi : i≤n) : P i≤1 := by rw [hn'];exact (div_le_one hnR).mpr (by exact_mod_cast hi)
  have hnodeM (i : ℕ) : P i≤P (i+1) := by simp only [hn',Nat.cast_add,Nat.cast_one];gcongr;linarith
  have hterm := signed_ordinary_cost hm v μ (l:=1/10) (by simpa using h0) ha (by linarith)
    (Rat.cast_pos.mpr hN) hN' hX hR hiBox (hnode0 j) (hnode1 _ hj) (Rat.cast_pos.mpr hk)
    (by simpa only [Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hD) hE
  let F (t : ℝ) := t*(a^2*directMajorant q a t)
  have hF : Continuous F := by unfold F directMajorant;fun_prop
  have hstep (i : ℕ) (hi : i<j) : (∫t in P i..P (i+1),F t)≤(step A X R n i:ℝ) := by
    let T := time n i
    let E := (factor A X R T:ℝ)
    let K := (X.hi:ℝ)/(1-(A:ℝ)*P (i+1))*E
    have hy := hnode1 (i+1) (by omega)
    have hd : 0<1-(A:ℝ)*P (i+1) := by linarith only [hA,mul_le_of_le_one_right hAP.le hy]
    have H := intervalIntegral.integral_mono_on (μ:=volume) (hnodeM i) (hF.intervalIntegrable _ _)
      ((continuous_id.mul_const K).intervalIntegrable _ _) (fun t ht=>by
        have ht0 := (hnode0 i).trans ht.1
        have ht1 := ht.2.trans hy
        have hpT : T.Contains t := ht
        have hG := product_bound hm v ζ hζ h0 (ha.trans hA) ht0 ht1
        change ‖originProduct q a t‖≤Real.exp (-(M*(r*t+(492/1000-I)*t^2-t^3/22))) at hG
        have hg := phase_sound (A:=A) hR hpT ht0 hI hI'
        have henv : ‖originProduct q a t‖≤E := by
          dsimp only [E,factor]
          split_ifs with hh
          · apply hG.trans ((Real.exp_le_exp.mpr (neg_le_neg ((mul_le_mul hX.1 hg
              (Rat.cast_nonneg.mpr hh) hmX.le)))).trans _)
            have h := SmallMassGrid.negExp_sound (X.lo*phase A R T) (mul_nonneg hx.le hh)
            simpa only [Rat.cast_mul] using h
          · simpa only [Rat.cast_one] using v.tenth_product_le_one hm0 ζ hζ ht0 ht1
        have hden : 1-(A:ℝ)*P (i+1)≤1-a*t := by nlinarith only [mul_le_mul ha ht.2 ht0 hAP.le]
        have hh := div_le_div₀ ((norm_nonneg _).trans henv) henv hd hden
        have hg' := subunit_direct_at_time q hq hp.le (by linarith) ht0 ht1
        have hposE := (norm_nonneg _).trans henv
        have hl := mul_le_mul hX.2 hh (div_nonneg (norm_nonneg _) ((lt_of_lt_of_le hd hden).le)) hXU.le
        change t*(a^2*directMajorant q a t)≤t*K
        apply mul_le_mul_of_nonneg_left _ ht0
        apply (mul_le_mul_of_nonneg_left hg' (sq_nonneg a)).trans
        dsimp only [K]
        calc _ = M*(‖originProduct q a t‖/(1-a*t)) := by unfold M;ring
             _ ≤ _ := hl
             _ = _ := by ring)
    simp only [intervalIntegral.integral_mul_const,id_eq,integral_id] at H
    apply H.trans
    have hround (x : ℚ) : x≤(⌈1000000*x⌉₊:ℚ)/1000000 := by
      rw [le_div_iff₀ (by norm_num),mul_comm];exact Nat.le_ceil _
    apply le_trans _ ((Rat.cast_le (K:=ℝ)).mpr (hround _))
    dsimp only [K,E,T,step,time,P]
    push_cast
    ring_nf
    exact le_rfl
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a:=P) (n:=j)
    (fun i _=>hF.intervalIntegrable (P i) (P (i+1)) (μ:=volume))
  rw [show P 0=0 by simp [P,node]] at hsum
  have hi : (∫t in (0:ℝ)..P j,F t)≤((∑i∈Finset.range j, step A X R n i:ℚ):ℝ) := by
    rw [←hsum,Rat.cast_sum];exact Finset.sum_le_sum fun i hi=>hstep i (Finset.mem_range.mp hi)
  have hcost' := (Rat.cast_lt (K:=ℝ)).mpr hcost
  simp only [price,Rat.cast_add,Rat.cast_one] at hcost'
  have h := prefix_lower hm0 v ζ hζ (P j)
  change 1≤signedTerm z a μ (P j)+(∫t in (0:ℝ)..P j,F t) at h
  linarith only [hcost',hterm,hi,h]

end Borcea.CompactFock.SignedPrefix
