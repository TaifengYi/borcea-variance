import Borcea.SeventeenFiniteClosurePhysical
import Borcea.SeventeenFiniteClosureChecker
import Borcea.FiniteCellsSlab

namespace Borcea.FiniteExclusions.CentroidCover
open FiniteCells BorceaVariance

/-- The sharp centered moment at seventeen tenths reduces the ordinary variance
increment to at most 11/8 per dyadic product step, before division by the degree. -/
theorem dyadic_slab1710 {n : ℕ} (hn : 0<n) (z : Fin n → ℂ) (c : ℂ) (hz : ∑j,z j=0)
    (hc : ∑j,‖z j-c‖^(17/10:ℝ)≤n) (k : ℕ) (hk : k ≤ 5)
    (hM : (2:ℝ)⁻¹^k ≤ ∏j,‖z j‖) :
    (∑j,‖z j‖^2)/(n:ℝ) ≤ 1+(k:ℝ)*(11/8)/(n:ℝ) := by
  have ll := Real.log_two_lt_d9.le
  have hlog : Real.log (16:ℝ) ≤ 14/5 := by
    rw [show (16:ℝ) = 2^4 by norm_num,Real.log_pow]
    linarith
  have hp : (16:ℝ)^(14/11:ℝ) ≤ 35 := by
    apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg (by norm_num) _) (by norm_num : (0:ℝ)≤35)
      (by decide : (11:ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  have hpos : 0 < logDeficit (16:ℝ) := by unfold logDeficit; linarith
  have ratio : powerDeficit (14/11) 16/logDeficit 16 ≤ 5/4 := by
    apply (div_le_iff₀ hpos).2
    unfold powerDeficit logDeficit
    linarith
  have hk0 : 0≤(k:ℝ) := Nat.cast_nonneg _
  have hk5 : (k:ℝ) ≤ 5 := by exact_mod_cast hk
  have hkl := mul_le_mul_of_nonneg_left ll hk0
  have he : -(11/7)*Real.log ((2:ℝ)⁻¹^k) = (11/7)*(k:ℝ)*Real.log 2 := by
    rw [Real.log_pow,Real.log_inv]; ring
  have hbudget := MomentCertificate.seventeenTenths_sharpBudget z c hz hc
  have hcap := product_slab_variance_cap hn z (t:=11/7) (L:=(2:ℝ)⁻¹^k)
    (by norm_num) (by norm_num) (by positivity) hM hbudget (X:=16) (by norm_num)
    (Or.inr (by rw [he]; unfold logDeficit; linarith))
  rw [he] at hcap
  norm_num at hcap
  apply hcap.trans
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hkd : 0≤(11/7:ℝ)*(k:ℝ)*Real.log 2 := by positivity
  have mul := mul_le_mul_of_nonneg_right ratio hkd
  linarith

theorem normalized_product_cover (t : Band) (P : ℚ) (tree : Tree) (radius : ℚ)
    (verified : acceptsWithProduct P t tree ⟨⟨0,radius⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩)
    {m : ℕ} (hl : 2 ≤ t.lo) (hm : t.lo ≤ m) (hmH : m ≤ t.hi) (hmN : m+1 ≤ 350)
    (hlog : (t.logLower:ℝ) ≤ Real.log ((m:ℝ)+1))
    (hrad : finiteRadius1710 (m+1) ≤ radius)
    (z : Fin (m+1) → ℂ) (i : Fin (m+1)) (a : ℝ) (ha : 0≤a) (hi : z i=(a:ℂ))
    (c : ℂ) (hz : ∑ j,z j=0) (hcost : ∑j, dist (z j) c^(17/10:ℝ)<(m+1:ℕ))
    (hfar : ∀w, (rootPoly z).derivative.eval w=0 → 1<dist (z i) w)
    (U : ℝ) (hU : (∑j,‖z j‖^2)/((m+1:ℕ):ℝ)≤U)
    (hUV : (((m+1:ℕ):ℝ)-2)/(((m+1:ℕ):ℝ)-1)*U≤(t.variance:ℝ))
    (hP : ∏j, ‖z j‖ ≤ (P:ℝ)) : False := by
  have far k h := (hfar k h).le
  obtain ⟨ζ,hζ,hf⟩ := physical_feasibility_of_cap (by omega : 2 ≤ m+1) z i a ha hi hz
    U t.variance hU hUV far
  have fit : t.EnvelopeWithProduct P a ‖mean (reciprocalFamily a ζ)‖ (secondMoment (reciprocalFamily a ζ))
      (factorMean (reciprocalFamily a ζ) a 1) :=
    physical_centroidEnvelopeWithProduct hl hm hmH hlog z i a ha hi c hz hcost hfar ζ hζ U hU hUV hP
  have har := (seventeenTenths_finite_radius (by omega : 3 ≤ m+1) hmN z i a hi c hz hcost far).le.trans
    (Rat.cast_le.mpr hrad)
  have hr : ‖mean (reciprocalFamily a ζ)‖ ≤ 1 := by
    have h := hf.mean_square.trans hf.second_le_one
    nlinarith [sq_nonneg (‖mean (reciprocalFamily a ζ)‖-1)]
  apply excludesWithProduct t tree fit _ verified
  simpa only [Cell.Contains,Interval.Contains,Rat.cast_zero,Rat.cast_one] using
    (show (0 ≤ a ∧ a ≤ (radius:ℝ)) ∧
      (0 ≤ ‖mean (reciprocalFamily a ζ)‖ ∧ ‖mean (reciprocalFamily a ζ)‖ ≤ 1) ∧
      (0 ≤ secondMoment (reciprocalFamily a ζ) ∧ secondMoment (reciprocalFamily a ζ) ≤ 1) ∧
      (0 ≤ (0:ℝ) ∧ (0:ℝ) ≤ 1) from
      ⟨⟨ha,har⟩,⟨norm_nonneg _,hr⟩,⟨QuadraticTangZhang.secondMoment_nonneg _,hf.second_le_one⟩,
        le_rfl,zero_le_one⟩)


/-- Join the low-product dimension bound to a dyadic high-product variance cap. -/
theorem degreeBound_of_product_pair (lo hi : Band) (lowTree highTree : Tree) (k : ℕ)
    (hk : k ≤ 5) (radius : ℚ)
    (low : acceptsWithProduct ((2:ℚ)⁻¹^k) lo lowTree ⟨⟨0,radius⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩)
    (high : acceptsWithProduct 1 hi highTree ⟨⟨0,radius⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩)
    {m : ℕ} (hl : 2 ≤ lo.lo) (hlh : 2 ≤ hi.lo) (hm : lo.lo ≤ m) (hm' : hi.lo ≤ m)
    (hmH : m ≤ lo.hi) (hmH' : m ≤ hi.hi) (hmN : m+1 ≤ 350)
    (ld : (lo.logLower:ℝ) ≤ Real.log ((m:ℝ)+1)) (hd : (hi.logLower:ℝ) ≤ Real.log ((m:ℝ)+1))
    (hr : finiteRadius1710 (m+1) ≤ radius)
    (V : ℝ) (hV : 0 ≤ V) (hdim : ((m+1:ℕ):ℝ)^3 ≤ V^17)
    (vl : (((m:ℝ)-1)/(m:ℝ))*V ≤ lo.variance)
    (vh : (((m:ℝ)-1)/(m:ℝ))*(1+(k:ℝ)*(11/8)/((m:ℝ)+1)) ≤ hi.variance)
    {p : ℝ} (hp : 17/10 ≤ p) : DegreeBound (m+1) p := by
  intro w i
  apply MarkedBound.mono (p:=17/10) _ (by norm_num) hp
  by_contra hbad
  obtain ⟨z,a,c,ha,hi',hz,hcost,hfar⟩ :=
    normalize_strict_counterexample (by omega : 2 ≤ m+1) (by norm_num : 0 < (17/10:ℝ)) w i hbad
  have h17 : ∑j, ‖z j-c‖^(17/10:ℝ)<(m+1:ℕ) := by simpa only [dist_eq_norm] using hcost
  have h33 := trial_cost_mono_unit (by omega : 0<m+1) (by norm_num : (0:ℝ)<33/20)
    (by norm_num : (33/20:ℝ)≤17/10) (fun j => ‖z j-c‖) (fun _ => norm_nonneg _) h17
  have idq : ((((m+1:ℕ):ℝ)-2)/(((m+1:ℕ):ℝ)-1)) = ((m:ℝ)-1)/(m:ℝ) := by push_cast; ring
  by_cases hb : ∏j, ‖z j‖ ≤ (2:ℝ)⁻¹^k
  · have hU := seventeenTenths_ordinary_cap (by omega : 0<m+1) z c hz hcost.le hV hdim
    apply normalized_product_cover lo _ lowTree radius low hl hm hmH hmN ld hr z i a ha hi' c hz hcost hfar V hU
    · simpa only [idq] using vl
    · simpa only [Rat.cast_pow,Rat.cast_inv,Rat.cast_ofNat] using hb
  · have hU := dyadic_slab1710 (by omega : 0<m+1) z c hz h17.le k hk (le_of_not_ge hb)
    apply normalized_product_cover hi 1 highTree radius high hlh hm' hmH' hmN hd hr z i a ha hi' c hz hcost hfar _ hU
    · rw [idq]
      simpa only [Nat.cast_add,Nat.cast_one] using vh
    · simpa [rootPoly,Polynomial.eval_prod] using (strict_centroid_product_33_20 z c hz h33).le

/-- A rational lower logarithm on this finite range, scaled at the nearest
lower power of two and bounded by the elementary logarithm tangent. -/
def logLower128 (n : ℚ) : ℚ := 7*(69314718/100000000)+2*(n-128)/(n+128)

theorem logLower128_sound (n : ℕ) (hn : 128 ≤ n) :
    (logLower128 n:ℝ) ≤ Real.log (n:ℝ) := by
  let x := ((n:ℝ)-128)/128
  have hnr : (128:ℝ) ≤ n := by exact_mod_cast hn
  have hx : 0≤x := div_nonneg (sub_nonneg.mpr hnr) (by norm_num)
  have hh := Real.le_log_one_add_of_nonneg hx
  have hnid : (n:ℝ) = 2^7*(1+x) := by dsimp [x]; ring
  conv_rhs => rw [hnid,Real.log_mul (by norm_num) (by linarith : 1+x≠0),Real.log_pow]
  have hrat : 2*x/(x+2) = 2*((n:ℝ)-128)/((n:ℝ)+128) := by
    apply (div_eq_div_iff (by linarith : x+2≠0) (by positivity : (n:ℝ)+128≠0)).2
    dsimp [x]
    ring
  rw [hrat] at hh
  unfold logLower128
  push_cast
  norm_num at ⊢
  linarith only [Real.log_two_gt_d9,hh]

def PairValid (lo hi : Band) (k L H : ℕ) (V : ℚ) : Prop :=
  141 ≤ L ∧ H ≤ 350 ∧ k ≤ 5 ∧ 2 ≤ lo.lo ∧ 2 ≤ hi.lo ∧ 0 ≤ V ∧
  ∀ m : Fin H, L ≤ m.val+1 →
    lo.lo ≤ m.val ∧ hi.lo ≤ m.val ∧ m.val ≤ lo.hi ∧ m.val ≤ hi.hi ∧
    lo.logLower ≤ logLower128 (m.val+1) ∧ hi.logLower ≤ logLower128 (m.val+1) ∧
    ((m.val:ℚ)+1)^3 ≤ V^17 ∧ (((m.val:ℚ)-1)/(m.val:ℚ))*V ≤ lo.variance ∧
    (((m.val:ℚ)-1)/(m.val:ℚ))*(1+(k:ℚ)*(11/8)/((m.val:ℚ)+1)) ≤ hi.variance

instance (lo hi : Band) (k L H : ℕ) (V : ℚ) : Decidable (PairValid lo hi k L H V) := by
  unfold PairValid
  infer_instance

theorem degreeBound_of_valid_pair (lo hi : Band) (lowTree highTree : Tree) (k L H : ℕ) (V : ℚ)
    (valid : PairValid lo hi k L H V)
    (low : acceptsWithProduct ((2:ℚ)⁻¹^k) lo lowTree ⟨⟨0,63/20⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩)
    (high : acceptsWithProduct 1 hi highTree ⟨⟨0,63/20⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩)
    {n : ℕ} (hn : L≤n) (hN : n≤H) {p : ℝ} (hp : 17/10≤p) : DegreeBound n p := by
  obtain ⟨hl,hH,hk,hlo,hhi,hV,vals⟩ := valid
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  obtain ⟨a,b,c,d,e,f,g,v,w⟩ := vals ⟨m,by omega⟩ hn
  have hh := logLower128_sound (m+1) (by omega)
  have lg : (logLower128 ((m:ℚ)+1):ℝ) ≤ Real.log ((m:ℝ)+1) := by simpa only [Nat.cast_add,Nat.cast_one] using hh
  have radius : finiteRadius1710 (m+1) ≤ 63/20 := by
    simp [finiteRadius1710,show ¬m+1≤20 by omega,show ¬m+1≤32 by omega,show ¬m+1≤60 by omega,
      show ¬m+1≤100 by omega,show ¬m+1≤140 by omega]
  apply degreeBound_of_product_pair lo hi lowTree highTree k hk _ low high hlo hhi a b c d
    (by omega) ((Rat.cast_le.mpr e).trans lg) ((Rat.cast_le.mpr f).trans lg) radius V
    (by exact_mod_cast hV) _ (by exact_mod_cast v) _ hp
  · push_cast
    exact_mod_cast g
  · have wr := (Rat.cast_le (K:=ℝ)).mpr w
    push_cast at wr
    exact wr

end Borcea.FiniteExclusions.CentroidCover
