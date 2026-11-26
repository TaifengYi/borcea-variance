import Borcea.SeventeenFiniteClosureEnvelope
import Borcea.SeventeenFiniteClosurePrimitive
import Borcea.CentroidFactorGap
import Borcea.CentroidCoefficientClosure

namespace Borcea.FiniteExclusions

open BorceaVariance MeasureTheory

set_option maxRecDepth 10000 in
private theorem logCap_nonneg : ∀ j : Fin 128, 0 ≤ (RootLog.row j).cap := by decide +kernel

private theorem degree_band_remainder {L m H : ℕ} (hL : 0<L) (hLm : L≤m) (hmH : m≤H)
    (q : Fin m → ℂ) (hq : ∀j, ‖q j‖ ≤ 1) (a K : ℝ) (hK0 : 0≤K) (hK1 : K<1)
    (hk : factorMean q a 1 ≤ K) :
    a^2*(∫ t in (0:ℝ)..1,t*directMajorant q a t) ≤
      a^2*((H:ℝ)/(L:ℝ))*(1-(1+(L:ℝ)*(1-K))*K^L)/(((L:ℝ)+1)*(1-K)^2) := by
  let g := 1-K
  have hg : 0<g := sub_pos.mpr hK1
  have hg1 : g≤1 := by dsimp [g]; linarith
  let F (u : ℕ) := ∫ t in (0:ℝ)..1, t*(1-g*t)^(u-1)
  have base (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : 0≤1-g*t ∧ 1-g*t≤1 := by
    constructor
    · exact sub_nonneg.mpr ((mul_le_of_le_one_right hg.le ht.2).trans hg1)
    · exact sub_le_self _ (mul_nonneg hg.le ht.1)
  have hF : F m ≤ F L := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      ((by fun_prop : Continuous (fun t : ℝ => t*(1-g*t)^(m-1))).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun t : ℝ => t*(1-g*t)^(L-1))).intervalIntegrable _ _)
    intro t ht
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (base t ht).1 (base t ht).2 (by omega)) ht.1
  have hF0 : 0≤F L := intervalIntegral.integral_nonneg (by norm_num) (fun t ht =>
    mul_nonneg ht.1 (pow_nonneg (base t ht).1 _))
  have rem := unit_direct_remainder (lt_of_lt_of_le hL hLm) q hq a (g:=g) (by simpa [g] using hk)
  change _ ≤ (m:ℝ)*F m at rem
  have mono := (mul_le_mul_of_nonneg_left hF (Nat.cast_nonneg (α:=ℝ) m)).trans
    (mul_le_mul_of_nonneg_right (show (m:ℝ)≤H by exact_mod_cast hmH) hF0)
  have val := unit_linear_integral hL hg
  change ((L:ℝ)+1)*(L:ℝ)*g^2*F L = _ at val
  rw [show 1-g=K by dsimp [g]; ring] at val
  apply (mul_le_mul_of_nonneg_left (rem.trans mono) (sq_nonneg a)).trans_eq
  change _ = a^2*((H:ℝ)/(L:ℝ))*(1-(1+(L:ℝ)*g)*K^L)/(((L:ℝ)+1)*g^2)
  rw [← val]
  have hLR : 0<(L:ℝ) := by exact_mod_cast hL
  field_simp

/-- The same normalized physical counterexample supplies every inequality of
the finite checker, throughout a closed band of critical counts. -/
theorem physical_centroidEnvelopeWithProduct {L m H : ℕ} {V logLB P : ℚ}
    (hL : 2≤L) (hLm : L≤m) (hmH : m≤H) (hlog : (logLB:ℝ)≤Real.log ((m:ℝ)+1))
    (z : Fin (m+1) → ℂ) (i : Fin (m+1)) (a : ℝ) (ha : 0≤a) (hi : z i=(a:ℂ))
    (c : ℂ) (hz : ∑ j,z j=0) (hcost : ∑j, dist (z j) c^(17/10:ℝ)<(m+1:ℕ))
    (hf : ∀w, (rootPoly z).derivative.eval w=0 → 1<dist (z i) w)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (U : ℝ) (hU : (∑j,‖z j‖^2)/((m+1:ℕ):ℝ)≤U)
    (hUV : (((m+1:ℕ):ℝ)-2)/(((m+1:ℕ):ℝ)-1)*U≤(V:ℝ))
    (hP : ∏j, ‖z j‖ ≤ (P:ℝ)) :
    let q := reciprocalFamily a ζ
    CentroidEnvelopeWithProduct L H V logLB P a ‖mean q‖ (secondMoment q) (factorMean q a 1) := by
  intro q
  let s := secondMoment q
  let r := ‖mean q‖
  have hm0 : 0<m := by omega
  have hn : 2≤m+1 := by omega
  have hf' w h := (hf w h).le
  obtain ⟨hcent,hfar,hV⟩ := FiniteBeta.critical_data hn z i a hi hz hf' ζ hζ U V hU hUV
  have h17 : ∑j, ‖z j-c‖^(17/10:ℝ)<(m+1:ℕ) := by simpa only [dist_eq_norm] using hcost
  have h33 := trial_cost_mono_unit (by omega : 0<m+1) (by norm_num : (0:ℝ)<33/20)
    (by norm_num : (33/20:ℝ)≤17/10) (fun j => ‖z j-c‖) (fun _ => norm_nonneg _) h17
  have hreg : (rootPoly z).derivative.eval (z i)≠0 := by
    intro he; have h := hf _ he; rw [dist_self] at h; linarith
  have hstrict (j : Fin m) : 1<‖(a:ℂ)-ζ j‖ := by
    have h : ζ j∈(rootPoly z).derivative.roots := by rw [← hζ]; simp
    simpa [hi,dist_eq_norm] using hf _ (Polynomial.isRoot_of_mem_roots h)
  have hs : s<1 := secondMoment_reciprocal_lt_one hm0 a ζ hstrict
  have hs0 : 0≤s := QuadraticTangZhang.secondMoment_nonneg q
  have hk0 := factorMean_nonneg q a 1
  have feas := feasible_of_critical_family hm0 a ha ζ hcent hfar hV
  have prod1 : ∏j, ‖z j‖ ≤ 1 := by
    simpa [rootPoly,Polynomial.eval_prod] using (strict_centroid_product_33_20 z c hz h33).le
  refine ⟨feas,hk0,?_,physical_centroid_factor_gap hm0 z c hz h33.le a ha ζ hζ hfar,?_,?_,?_,?_⟩
  · have pow := pow_le_pow_left₀ hk0 (seventeenTenths_factor_power hn z c hz h17.le a ζ hζ hfar) 11
    change _ ≤ (s^(4/11:ℝ))^11 at pow
    rw [← Real.rpow_mul_natCast hs0] at pow
    norm_num at pow
    exact pow
  · intro b hb hpos
    have h := (FiniteBeta.physical_beta_box hn z i a ha hi hz hf' ζ hζ U V hU hUV b hpos hb).1
    have ub := factorMean_sq_le_beta hm0 q a 1
    simp only [beta,one_pow,mul_one] at ub
    change (b.betaH V:ℝ) ≤ 2*a*(mean q).re-a^2*secondMoment q at h
    linarith
  · intro j hj
    have low := physical_log_lower hn z i a hi hreg ζ hζ
    have cap := RootLog.physical_log_cap hn z i a ha hi c hz h33.le hreg j hj
    change Real.log ((m+1:ℕ):ℝ) ≤ _+(m:ℝ)/2*(s-1) at low
    push_cast at low
    change _ ≤ (m:ℝ)*(RootLog.row j).cap+3/4 at cap
    have cap0 : 0≤((RootLog.row j).cap:ℝ) := by exact_mod_cast logCap_nonneg j
    have d1 := mul_le_mul_of_nonneg_right (show (m:ℝ)≤H by exact_mod_cast hmH) cap0
    have d2 := mul_le_mul_of_nonpos_right (show (L:ℝ)≤m by exact_mod_cast hLm) (sub_nonpos.mpr hs.le)
    change _ ≤ _+(L:ℝ)*(s-1)/2+3/4
    linarith only [hlog,low,cap,d1,d2]
  · intro K hk hk1 M hM
    have hmarked := marked_product_le_twice z i c hz h17.le
    rw [hi,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha] at hmarked
    have hp := (le_min hP hmarked).trans hM
    have hM0 := (Finset.prod_nonneg (fun j (_ : j∈Finset.univ) => norm_nonneg (z j))).trans hp
    have K0 := hk0.trans hk
    have hq j : ‖q j‖≤1 := by
      simp only [q,reciprocalFamily,norm_inv]; exact inv_le_one_of_one_le₀ (hfar j)
    have rem := degree_band_remainder (by omega : 0<L) hLm hmH q hq a K K0 hk1 hk
    have prim := direct_physical_integral_bound hm0 z i hi hreg ζ hζ hk hp
    have mfrac : (m:ℝ)/((m:ℝ)+1) ≤ (H:ℝ)/((H:ℝ)+1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [show (m:ℝ)≤H by exact_mod_cast hmH]
    have sPow : (Real.sqrt s)^m ≤ s^(L/2:ℕ) := by
      conv_rhs => rw [← Real.sq_sqrt hs0,← pow_mul]
      exact pow_le_pow_of_le_one (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hs.le) (by omega)
    have coef := mul_le_mul mfrac sPow (pow_nonneg (Real.sqrt_nonneg _) _) (by positivity)
    have mid := mul_le_mul_of_nonneg_right coef (mul_nonneg hM0 (norm_nonneg (mean q)))
    have kPow := pow_le_pow_of_le_one K0 hk1.le hLm
    change 1 ≤ K^m+_*(M*‖mean q‖*(Real.sqrt s)^m)+_ at prim
    change 1 ≤ K^L+_*M*‖mean q‖*s^(L/2:ℕ)+_
    linarith only [prim,rem,kPow,mid]
  · intro A w b d hA hw hb hd hd1 hy hVw hbw hnum
    have hV0 := (QuadraticTangZhang.secondMoment_nonneg ζ).trans hV
    have hA0 := ha.trans hA
    have hLR : (1:ℝ)<L := by exact_mod_cast (show 1<L by omega)
    have hmR : (L:ℝ)≤m := by exact_mod_cast hLm
    have hden : 0<((L:ℝ)-1)*(1-d)^3*(1-b/(1-d))^2 :=
      mul_pos (mul_pos (by linarith) (pow_pos (sub_pos.mpr hd1) _)) (sq_pos_of_pos (sub_pos.mpr hy))
    have hnum' : 2*(V:ℝ)*d^(m-1)+2*A^3/(((m:ℝ)-1)*(1-d)^3*(1-b/(1-d))^2)<1 := by
      apply lt_of_le_of_lt (add_le_add _ _) hnum
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hd hd1.le (by omega)) (by positivity)
      · apply div_le_div_of_nonneg_left (by positivity) hden
        gcongr
    have hδ := reciprocal_moment_B hm0 a ζ hcent (fun j => norm_pos_iff.mp
      (zero_lt_one.trans_le (hfar j))) hV
    have hr : r<1 := by
      have hr2 : r^2 ≤ s := feas.mean_square
      nlinarith only [hs,hr2,sq_nonneg (r-1)]
    exact centered_coefficient_exclusion (by omega) z i ha hi hreg ζ hζ prod1 hA hV0 hb hd hd1 hy
      hVw hbw hnum' hs.le hr hw hδ

theorem physical_centroidEnvelope {L m H : ℕ} {V logLB : ℚ}
    (hL : 2≤L) (hLm : L≤m) (hmH : m≤H) (hlog : (logLB:ℝ)≤Real.log ((m:ℝ)+1))
    (z : Fin (m+1) → ℂ) (i : Fin (m+1)) (a : ℝ) (ha : 0≤a) (hi : z i=(a:ℂ))
    (c : ℂ) (hz : ∑ j,z j=0) (hcost : ∑j, dist (z j) c^(17/10:ℝ)<(m+1:ℕ))
    (hf : ∀w, (rootPoly z).derivative.eval w=0 → 1<dist (z i) w)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (U : ℝ) (hU : (∑j,‖z j‖^2)/((m+1:ℕ):ℝ)≤U)
    (hUV : (((m+1:ℕ):ℝ)-2)/(((m+1:ℕ):ℝ)-1)*U≤(V:ℝ)) :
    let q := reciprocalFamily a ζ
    CentroidEnvelope L H V logLB a ‖mean q‖ (secondMoment q) (factorMean q a 1) := by
  have h33 := trial_cost_mono_unit (by omega : 0<m+1) (by norm_num : (0:ℝ)<33/20)
    (by norm_num : (33/20:ℝ)≤17/10) (fun j => ‖z j-c‖) (fun _ => norm_nonneg _)
    (show ∑j, ‖z j-c‖^(17/10:ℝ)<(m+1:ℕ) by simpa only [dist_eq_norm] using hcost)
  apply physical_centroidEnvelopeWithProduct hL hLm hmH hlog z i a ha hi c hz hcost hf ζ hζ U hU hUV
  simpa [rootPoly,Polynomial.eval_prod] using (strict_centroid_product_33_20 z c hz h33).le

end Borcea.FiniteExclusions
