import Borcea.CentroidSignedPhysical
import Borcea.CentroidFarClosure
import Borcea.StrictCounterexample

namespace Borcea.FiniteExclusions.SignedCover
open BorceaVariance CentroidCover FiniteCells

theorem normalized_signed_cover {P : ℚ} (t : Band) (tree : Tree) (radius : ℚ)
    (verified : accepts P t tree ⟨⟨0,radius⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true)
    {m : ℕ} (hL : 2 ≤ t.lo) (hm : t.lo≤m) (hmH : m≤t.hi)
    (hlog : (t.logLower:ℝ)≤Real.log ((m:ℝ)+1)) (z : Fin (m+1) → ℂ) (i : Fin (m+1))
    (a : ℝ) (ha : 0≤a) (hmax : a≤(radius:ℝ)) (hi : z i=(a:ℂ)) (c : ℂ) (hz : ∑ j,z j=0)
    (cost : ∑ j,dist (z j) c^(17/10:ℝ)<(m+1:ℕ))
    (hf : ∀ w, (rootPoly z).derivative.eval w=0 → 1<dist (z i) w)
    (U : ℝ) (hU : (∑ j,‖z j‖^2)/((m+1:ℕ):ℝ)≤U)
    (hUV : (((m+1:ℕ):ℝ)-2)/(((m+1:ℕ):ℝ)-1)*U ≤ (t.variance:ℝ))
    (hP : ∏ j, ‖z j‖ ≤ (P:ℝ)) : False := by
  obtain ⟨ζ,hζ,feas⟩ := physical_feasibility_of_cap (by omega : 2≤m+1) z i a ha hi hz
    U t.variance hU hUV (fun w hw => (hf w hw).le)
  have ext := physical_signedCover t hL hm hmH hlog z i a ha hi c hz cost hf ζ hζ U hU hUV hP
  have hr : ‖mean (reciprocalFamily a ζ)‖ ≤ 1 := by
    have h := feas.mean_square.trans feas.second_le_one
    nlinarith [sq_nonneg (‖mean (reciprocalFamily a ζ)‖-1)]
  apply SignedCover.excludes t tree ext _ verified
  simpa only [Cell.Contains,Interval.Contains,Rat.cast_zero,Rat.cast_one] using
    (show (0≤a ∧ a≤(radius:ℝ)) ∧ (0≤‖mean (reciprocalFamily a ζ)‖ ∧ ‖mean (reciprocalFamily a ζ)‖≤1) ∧
      (0≤secondMoment (reciprocalFamily a ζ) ∧ secondMoment (reciprocalFamily a ζ)≤1) ∧
      (0≤(0:ℝ) ∧ (0:ℝ)≤1) from
      ⟨⟨ha,hmax⟩,⟨norm_nonneg _,hr⟩,⟨QuadraticTangZhang.secondMoment_nonneg _,feas.second_le_one⟩,
        le_rfl,zero_le_one⟩)

theorem degreeBound_of_signed_band (t : Band) (tree : Tree)
    (accepted : accepts 1 t tree ⟨⟨0,4⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true)
    {m : ℕ} (h180 : 179≤m) (hL : 2≤t.lo) (hm : t.lo≤m) (hmH : m≤t.hi)
    (hV : 0 ≤ t.variance) (hv : ((t.hi:ℚ)+1)^3≤t.variance^17)
    (hlog : (t.logLower:ℝ)≤Real.log ((m:ℝ)+1)) {p : ℝ} (hp : 17/10≤p) : DegreeBound (m+1) p := by
  intro w i
  apply MarkedBound.mono (p:=17/10) _ (by norm_num) hp
  by_contra hbad
  obtain ⟨z,a,c,ha,hi,hz,cost,hf⟩ := normalize_strict_counterexample
    (by omega : 2≤m+1) (by norm_num : (0:ℝ)<17/10) w i hbad
  have h33 := trial_cost_mono_unit (by omega : 0<m+1) (by norm_num : (0:ℝ)<33/20)
    (by norm_num : (33/20:ℝ)≤17/10) (fun j => dist (z j) c) (fun _ => dist_nonneg) cost
  have hmax := outer_mark_lt_four h180 z i a hi c hz h33 (fun w hw => (hf w hw).le)
  have hP : ∏ j, ‖z j‖ ≤ ((1:ℚ):ℝ) := by
    simpa [rootPoly,Polynomial.eval_prod] using
      (strict_centroid_product_33_20 z c hz (by simpa only [dist_eq_norm] using h33)).le
  have hVp : 0≤(t.variance:ℝ) := by exact_mod_cast hV
  have hdim : ((m+1:ℕ):ℝ)^3≤(t.variance:ℝ)^17 := by
    have bound := (Rat.cast_le (K:=ℝ)).mpr hv
    push_cast at bound ⊢
    apply le_trans _ bound
    apply pow_le_pow_left₀ (by positivity) _ 3
    exact_mod_cast Nat.add_le_add_right hmH 1
  have hU := seventeenTenths_ordinary_cap (by omega : 0<m+1) z c hz cost.le hVp hdim
  have ratio : (((m+1:ℕ):ℝ)-2)/(((m+1:ℕ):ℝ)-1)≤1 := by
    have : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
    push_cast; apply (div_le_one (by linarith)).mpr; linarith
  exact normalized_signed_cover t tree 4 accepted hL hm hmH hlog z i a ha
    (by exact_mod_cast hmax.le) hi c hz cost hf t.variance hU (mul_le_of_le_one_left hVp ratio) hP

/-- A short elementary logarithmic witness based on four equal factors above 128. -/
theorem logLower_fourth {n : ℕ} {x b : ℚ} (hx : 0≤x)
    (hn : 128*(1+x)^4≤(n:ℚ)) (hb : b≤7*(69314718/100000000)+8*x/(2+x)) :
    (b:ℝ)≤Real.log (n:ℝ) := by
  have hx' : 0≤(x:ℝ) := by exact_mod_cast hx
  have hu := Real.le_log_one_add_of_nonneg hx'
  have hn' : (2:ℝ)^7*(1+(x:ℝ))^4 ≤ n := by
    norm_num
    exact_mod_cast hn
  have hl := Real.log_le_log (by positivity : 0<(2:ℝ)^7*(1+(x:ℝ))^4) hn'
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow] at hl
  have hh := (Rat.cast_le (K:=ℝ)).mpr hb
  push_cast at hh
  rw [add_comm 2 (x:ℝ),show 8*(x:ℝ)/((x:ℝ)+2)=4*(2*(x:ℝ)/((x:ℝ)+2)) by ring] at hh
  norm_num only [Nat.cast_ofNat] at hl
  linarith only [hh,hl,hu,Real.log_two_gt_d9]

end Borcea.FiniteExclusions.SignedCover
