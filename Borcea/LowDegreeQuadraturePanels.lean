import Borcea.LowDegreeQuadratureBounds

namespace Borcea.LowDegreeCover.ProjectedQuadrature
open BorceaVariance Certificate MeasureTheory FiniteExclusions

def segment (m : ℕ) (s H A K ah l u : ℚ) : ℚ :=
  let d := max 0 (1-ah*u)
  let v := quadraticValue H A
  let e := linearValue K
  let p := fun x => upperHalfPower precision x (m-1)
  let k := fun x => upperPower precision x (m-1)
  let rb := fun t => p (retainedBaseRat m (d^2) (v t))
  let rl := fun t => k (retainedBaseRat m d (e t))
  min (min ((m:ℚ)*cb m s*QuadraticTangZhang.chordOne l u (p (v l)) (p (v u)))
    ((m:ℚ)*cl m s*QuadraticTangZhang.chordOne l u (k (e l)) (k (e u))))
    (min ((m:ℚ)*s*QuadraticTangZhang.chordOne l u (rb l) (rb u))
      ((m:ℚ)*s*QuadraticTangZhang.chordOne l u (rl l) (rl u)))

theorem segment_sound {m : ℕ} (hm : 3≤m) (q : Fin m → ℂ) (hq : ∀j, ‖q j‖≤1)
    (a : ℝ) (ha : 0≤a) {s H A K ah l u : ℚ} (hupper : a≤(ah:ℝ)) (hs : secondMoment q≤(s:ℝ))
    (hA0 : 0≤A) (hA : (A:ℝ)≤a^2*secondMoment q) (hH : (H:ℝ)≤2*a*(mean q).re-a^2*secondMoment q)
    (hK : factorMean q a 1≤(K:ℝ)) (hl : 0≤l) (hlu : l≤u) (hu : u≤1) :
    (∫ t in (l:ℝ)..(u:ℝ), t*directMajorant q a t) ≤ (segment m s H A K ah l u:ℝ) := by
  let D := max 0 (1-ah*u)
  let b := quadraticEnvelope H A
  let e := linearEnvelope K
  have h0 : 0<m := by omega
  have h2 : 2≤m := by omega
  have hp : (1:ℝ)≤((m-1:ℕ):ℝ)/2 := by
    have : (2:ℝ)≤(m-1:ℕ) := by exact_mod_cast (show 2≤m-1 by omega)
    linarith
  have hnat : (1:ℝ)≤(m-1:ℕ) := by exact_mod_cast (show 1≤m-1 by omega)
  have lf : (l:ℝ)∈Set.Icc (0:ℝ) 1 := ⟨by exact_mod_cast hl,by exact_mod_cast hlu.trans hu⟩
  have uf : (u:ℝ)∈Set.Icc (0:ℝ) 1 := ⟨by exact_mod_cast hl.trans hlu,by exact_mod_cast hu⟩
  have sub : Set.Icc (l:ℝ) (u:ℝ)⊆Set.Icc (0:ℝ) 1 := fun _ ht => ⟨lf.1.trans ht.1,ht.2.trans uf.2⟩
  have prof (t) (ht : t∈Set.Icc (0:ℝ) 1) := profiles h0 q a hA hH hK ht
  have b0 t (ht : t∈Set.Icc (0:ℝ) 1) := (beta_nonneg h0 q a t).trans (prof t ht).1
  have e0 t (ht : t∈Set.Icc (0:ℝ) 1) := (factorMean_nonneg q a t).trans (prof t ht).2
  have db t (ht : t∈Set.Icc (0:ℝ) 1) := direct_pointwise h2 q hq a t hs (prof t ht).1 (prof t ht).2
  have fc : Continuous (fun t : ℝ => t*directMajorant q a t) := by unfold directMajorant; fun_prop
  have sr : 0≤s := by exact_mod_cast (QuadraticTangZhang.secondMoment_nonneg q).trans hs
  have oc : 0≤omissionBound m := by exact_mod_cast (omissionConstant_nonneg m 1).trans (omissionBound_sound m)
  have cB : 0≤(m:ℚ)*cb m s := mul_nonneg (by positivity) (le_min (upperRoot_spec _).1 (mul_nonneg oc sr))
  have cL : 0≤(m:ℚ)*cl m s := by dsimp [cl]; positivity
  have cR : 0≤(m:ℚ)*s := by positivity
  have h1 := segment_majorant_one_scaled hl hlu hu cB fc.continuousOn
    (quadratic_envelope_power_convex hA0 hp b0) (quadratic_envelope_power_continuous H A
      (by positivity : 0≤((m-1:ℕ):ℝ)/2)).continuousOn
    (fun t ht => by simpa only [Rat.cast_mul,Rat.cast_natCast,mul_assoc,mul_comm,mul_left_comm] using
      mul_le_mul_of_nonneg_left (db t (sub ht)).1 (sub ht).1)
    (quadratic_envelope_power_rounded (by decide : 0<precision) H A l (b0 _ lf) (m-1))
    (quadratic_envelope_power_rounded (by decide : 0<precision) H A u (b0 _ uf) (m-1))
  have h2' := segment_majorant_one_scaled hl hlu hu cL fc.continuousOn
    (linear_envelope_power_convex K hnat e0) (linear_envelope_power_continuous K
      (by positivity : 0≤((m-1:ℕ):ℝ))).continuousOn
    (fun t ht => by simpa only [Rat.cast_mul,Rat.cast_natCast,Real.rpow_natCast,mul_assoc,mul_comm,mul_left_comm] using
      mul_le_mul_of_nonneg_left (db t (sub ht)).2 (sub ht).1)
    (linear_envelope_power_rounded (by decide : 0<precision) K l (e0 _ lf) (m-1))
    (linear_envelope_power_rounded (by decide : 0<precision) K u (e0 _ uf) (m-1))
  let RB := fun t => retainedBase m ((D:ℝ)^2) (b t)
  let RL := fun t => retainedBase m (D:ℝ) (e t)
  have dcast : (D:ℝ)=max 0 (1-(ah:ℝ)*(u:ℝ)) := by simp [D]
  have rep t (ht : t∈Set.Icc (l:ℝ) (u:ℝ)) := direct_retained_bound h2 q hq ha hupper
    (sub ht).1 ht.2 (prof t (sub ht)).1 (prof t (sub ht)).2
  have rep' t (ht : t∈Set.Icc (l:ℝ) (u:ℝ)) : directMajorant q a t ≤
      (m:ℝ)*(s:ℝ)*min ((RB t)^(((m-1:ℕ):ℝ)/2)) ((RL t)^(m-1)) := by
    have h := rep t ht
    dsimp only at h
    rw [← dcast] at h
    have hh : 0≤min ((RB t)^(((m-1:ℕ):ℝ)/2)) ((RL t)^(m-1)) :=
      le_min (Real.rpow_nonneg (le_max_left _ _) _) (pow_nonneg (le_max_left _ _) _)
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) hh)
  have bc : Continuous b := by change Continuous (fun t : ℝ => 1-(H:ℝ)*t-(A:ℝ)*t*(1-t)); fun_prop
  have ec : Continuous e := by change Continuous (fun t : ℝ => 1-(1-(K:ℝ))*t); fun_prop
  have cvb : ConvexOn ℝ (Set.Icc (0:ℝ) 1) b :=
    convex_quadratic_majorant (convex_Icc _ _) _ (by exact_mod_cast hA0)
  have cve : ConvexOn ℝ (Set.Icc (0:ℝ) 1) e := convex_linear_majorant (convex_Icc _ _) _
  have Bval (t : ℚ) : (RB (t:ℝ))^(((m-1:ℕ):ℝ)/2) ≤ (upperHalfPower precision
      (retainedBaseRat m (D^2) (quadraticValue H A t)) (m-1):ℝ) := by
    have h := upperHalfPower_sound (by decide : 0<precision)
      (show 0≤retainedBaseRat m (D^2) (quadraticValue H A t) from le_max_left _ _) (m-1)
    simpa only [retainedBase_cast,Rat.cast_pow,quadraticValue_cast] using h
  have Lval (t : ℚ) : (RL (t:ℝ))^(m-1) ≤ (upperPower precision
      (retainedBaseRat m D (linearValue K t)) (m-1):ℝ) := by
    have h := upperPower_sound (by decide : 0<precision)
      (show 0≤retainedBaseRat m D (linearValue K t) from le_max_left _ _) (m-1)
    simpa only [retainedBase_cast,linearValue_cast] using h
  have h3 := segment_majorant_one_scaled hl hlu hu cR fc.continuousOn
    (convex_nonnegative_rpow (retained_base_convex h2 cvb ((D:ℝ)^2))
      (fun _ _ => le_max_left _ _) hp)
    (((Real.continuous_rpow_const (by positivity : 0≤((m-1:ℕ):ℝ)/2)).comp
      (retained_base_continuous m ((D:ℝ)^2) bc)).continuousOn)
    (fun t ht => by
      have hb := (rep' t ht).trans (mul_le_mul_of_nonneg_left (min_le_left _ _)
        (by exact_mod_cast cR : 0≤(m:ℝ)*(s:ℝ)))
      simpa only [Rat.cast_mul,Rat.cast_natCast,mul_assoc,mul_comm,mul_left_comm] using
        mul_le_mul_of_nonneg_left hb (sub ht).1)
    (Bval l) (Bval u)
  have cvr : ConvexOn ℝ (Set.Icc (0:ℝ) 1) (fun t => (RL t)^(m-1)) := by
    simpa only [Real.rpow_natCast] using convex_nonnegative_rpow
      (retained_base_convex h2 cve (D:ℝ)) (fun _ _ => le_max_left _ _) hnat
  have h4 := segment_majorant_one_scaled hl hlu hu cR fc.continuousOn cvr
    ((retained_base_continuous m (D:ℝ) ec).pow (m-1)).continuousOn
    (fun t ht => by
      have he := (rep' t ht).trans (mul_le_mul_of_nonneg_left (min_le_right _ _)
        (by exact_mod_cast cR : 0≤(m:ℝ)*(s:ℝ)))
      simpa only [Rat.cast_mul,Rat.cast_natCast,mul_assoc,mul_comm,mul_left_comm] using
        mul_le_mul_of_nonneg_left he (sub ht).1)
    (Lval l) (Lval u)
  simpa only [segment,Rat.cast_min] using le_min (le_min h1 h2') (le_min h3 h4)

end Borcea.LowDegreeCover.ProjectedQuadrature
