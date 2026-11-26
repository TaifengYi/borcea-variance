import Borcea.CentroidSignedCover

namespace Borcea.FiniteExclusions.SignedCover
open BorceaVariance CentroidCover FiniteCells

set_option maxRecDepth 10000 in
private theorem nonneg_log_row : ∀ j : Fin 128, 0≤(RootLog.row j).cap := by decide +kernel

theorem physical_signedCoverWith {m : ℕ} (R : Register) (t : Band) {P : ℚ}
    (hL : 2≤t.lo) (hLm : t.lo≤m) (hmH : m≤t.hi) (hlog : (t.logLower:ℝ)≤Real.log ((m:ℝ)+1))
    (z : Fin (m+1) → ℂ) (i : Fin (m+1)) (a : ℝ) (ha : 0≤a) (hi : z i=(a:ℂ))
    (c : ℂ) (hz : ∑ j,z j=0) (hcost : ∑ j,dist (z j) c^(17/10:ℝ)<(m+1:ℕ))
    (hf : ∀ w, (rootPoly z).derivative.eval w=0 → 1<dist (z i) w)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (U : ℝ) (hU : (∑ j,‖z j‖^2)/((m+1:ℕ):ℝ)≤U)
    (hUV : (((m+1:ℕ):ℝ)-2)/(((m+1:ℕ):ℝ)-1)*U≤(t.variance:ℝ))
    (hP : ∏ j, ‖z j‖ ≤ (P:ℝ))
    (reg : let q := reciprocalFamily a ζ
      ∀ b : Box, b.Contains a ‖mean q‖ (secondMoment q) → b.ah≤R.upper b.ah →
        0≤R.cap b.ah ∧ Real.log ‖(rootPoly z).derivative.eval (z i)‖≤(m:ℝ)*R.cap b.ah+R.offset b.ah) :
    let q := reciprocalFamily a ζ
    ExtraWith R P t a ‖mean q‖ (secondMoment q) (factorMean q a 1) := by
  intro q
  have hm : 0<m := by omega
  have hfar j : 1≤‖(a:ℂ)-ζ j‖ := by
    have h : ζ j∈(rootPoly z).derivative.roots := by rw [← hζ]; simp
    simpa [hi,dist_eq_norm] using (hf _ (Polynomial.isRoot_of_mem_roots h)).le
  have hd : (rootPoly z).derivative.eval (z i)≠0 := by
    intro he; have h := hf _ he; rw [dist_self] at h; linarith
  have h17 : ∑ j, ‖z j-c‖^(17/10:ℝ)<(m+1:ℕ) := by simpa only [dist_eq_norm] using hcost
  have base := physical_centroidEnvelopeWithProduct hL hLm hmH hlog z i a ha hi c hz hcost hf
    ζ hζ U hU hUV hP
  have hm' : (m:ℝ)≤t.hi := by exact_mod_cast hmH
  have hL' : (t.lo:ℝ)≤m := by exact_mod_cast hLm
  refine ⟨base,?_,?_,?_⟩
  · intro b hb hu
    obtain ⟨hpos,hcap⟩ := reg b hb hu
    have upper := mul_le_mul_of_nonneg_right hm' (show 0≤(R.cap b.ah:ℝ) by exact_mod_cast hpos)
    have lower := physical_log_lower (by omega : 2≤m+1) z i a hi hd ζ hζ
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at lower
    have lo := mul_le_mul_of_nonpos_right hL' (sub_nonpos.mpr base.feasible.second_le_one)
    have sh := mul_le_mul_of_nonneg_left (sub_le_sub_right hb.2.2.2.2.2 1) (Nat.cast_nonneg t.lo : (0:ℝ)≤t.lo)
    linarith only [hlog,lower,hcap,upper,lo,sh]
  · intro b B hb hu hB hp hcheck
    obtain ⟨hpos,hcap⟩ := reg b hb hu
    have ht : Real.log ‖(rootPoly z).derivative.eval (z i)‖-Real.log ((m:ℝ)+1) ≤
        (logDiffWith R t b:ℝ) := by
      dsimp only [logDiffWith]; push_cast
      linarith only [hcap,hlog,mul_le_mul_of_nonneg_right hm' (show 0≤(R.cap b.ah:ℝ) by exact_mod_cast hpos)]
    exact signed_factor_log (by omega) hLm hmH z i ha hb.2.1 hi hz ζ hζ hfar hb.2.2.2.2.2 ht
      (by exact_mod_cast hp) (by simpa only [Rat.cast_le,Rat.cast_mul,Rat.cast_pow,Rat.cast_sub,
        Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hcheck)
      (by exact_mod_cast hB)
  · intro A K hA hK hK1 hk hmono
    have hmarked := marked_product_le_twice z i c hz h17.le
    rw [hi,Complex.norm_real,Real.norm_of_nonneg ha] at hmarked
    exact degree_monotone_primitive hm hLm hmH z i ha hA hi hd ζ hζ hfar hK hK1 hk
      (le_min hP hmarked) base.feasible.second_le_one hmono

theorem physical_signedCover {m : ℕ} (t : Band) {P : ℚ}
    (hL : 2≤t.lo) (hLm : t.lo≤m) (hmH : m≤t.hi) (hlog : (t.logLower:ℝ)≤Real.log ((m:ℝ)+1))
    (z : Fin (m+1) → ℂ) (i : Fin (m+1)) (a : ℝ) (ha : 0≤a) (hi : z i=(a:ℂ))
    (c : ℂ) (hz : ∑ j,z j=0) (hcost : ∑ j,dist (z j) c^(17/10:ℝ)<(m+1:ℕ))
    (hf : ∀ w, (rootPoly z).derivative.eval w=0 → 1<dist (z i) w)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (U : ℝ) (hU : (∑ j,‖z j‖^2)/((m+1:ℕ):ℝ)≤U)
    (hUV : (((m+1:ℕ):ℝ)-2)/(((m+1:ℕ):ℝ)-1)*U≤(t.variance:ℝ))
    (hP : ∏ j, ‖z j‖ ≤ (P:ℝ)) :
    let q := reciprocalFamily a ζ
    Extra P t a ‖mean q‖ (secondMoment q) (factorMean q a 1) := by
  apply physical_signedCoverWith coarse t hL hLm hmH hlog z i a ha hi c hz hcost hf ζ hζ U hU hUV hP
  intro q b hb hu
  let j := rowFor b.ah
  have hd : (rootPoly z).derivative.eval (z i)≠0 := by
    intro he; have h := hf _ he; rw [dist_self] at h; linarith
  have h17 : ∑ j, ‖z j-c‖^(17/10:ℝ)<(m+1:ℕ) := by simpa only [dist_eq_norm] using hcost
  have h33 := trial_cost_mono_unit (by omega : 0<m+1) (by norm_num : (0:ℝ)<33/20)
    (by norm_num : (33/20:ℝ)≤17/10) (fun j => ‖z j-c‖) (fun _ => norm_nonneg _) h17
  have hcap := RootLog.physical_log_cap (by omega : 2≤m+1) z i a ha hi c hz h33.le hd j
    (hb.2.1.trans (by exact_mod_cast hu))
  exact ⟨nonneg_log_row j,by simpa only [coarse,Nat.add_sub_cancel,Rat.cast_div,
    Rat.cast_ofNat] using hcap⟩

end Borcea.FiniteExclusions.SignedCover
