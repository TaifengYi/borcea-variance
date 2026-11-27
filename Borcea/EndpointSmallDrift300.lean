import Borcea.EndpointProfilePanels
import Borcea.EndpointSmallMarkQuadrature
import Borcea.EndpointSignedCoreRadius

namespace Borcea
open BorceaVariance MeasureTheory EndpointProfile

/-- The logarithmic median disk excludes every angle through degree 795 at radius 0.12. -/
theorem EndpointViolation.three_twentyfifths_radius_gt_through795 {m : ℕ}
    (hm : 299 ≤ m) (hm1 : m ≤ 794) {z : Fin (m+1) → ℂ} {i : Fin (m+1)}
    {a : ℝ} (v : EndpointViolation z i a) : 3/25 < a := by
  by_contra! ha
  have hmR : 299 ≤ (m:ℝ) := by exact_mod_cast hm
  have hmU : (m:ℝ) ≤ 794 := by exact_mod_cast hm1
  have hcard : (rootPoly z).derivative.roots.card = m := by
    rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots,Polynomial.natDegree_derivative]
    simp [rootPoly]
  have enum := multiset_fin_enumeration (rootPoly z).derivative.roots
  rw [hcard] at enum
  obtain ⟨ζ,hζ⟩ := enum
  have hs := secondMoment_reciprocal_lt_one (by omega : 0<m) a ζ (fun j => by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [← hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj))
  let b : ℝ := 1+(3/25:ℝ)^2
  have hb : 0 < b := by norm_num [b]
  have hdec : 2/300 ≤ Real.log b := le_trans (by norm_num [b])
    (Real.one_sub_inv_le_log_of_pos hb)
  have hlogb : Real.log b ≤ 14298/1000000 := (Real.log_le_iff_le_exp hb).mpr
    (le_trans (by norm_num [b]) (Real.quadratic_le_exp_of_nonneg
      (by norm_num : (0:ℝ)≤14298/1000000)))
  have he : Real.exp (20/3:ℝ) ≤ 787 := by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ)≠0) (by norm_num)
    rw [←Real.exp_nat_mul,show ((3:ℕ):ℝ)*(20/3)=(20:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le
      (show Real.exp 1 ≤ 27183/10000 by linarith [Real.exp_one_lt_d9]) 20).trans (by norm_num)
  have he1 : Real.exp (1/100:ℝ) ≤ 100/99 := by
    have h := Real.add_one_le_exp (-(1/100:ℝ))
    rw [Real.exp_neg,←one_div,le_div_iff₀ (Real.exp_pos _)] at h
    linarith
  have h795 : 20/3+1/100 ≤ Real.log 795 := by
    apply (Real.le_log_iff_exp_le (by norm_num)).mpr
    rw [Real.exp_add]
    exact (mul_le_mul he he1 (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
  have hratio := Real.log_le_sub_one_of_pos (show 0<795/((m:ℝ)+1) by positivity)
  rw [Real.log_div (by norm_num) (by positivity)] at hratio
  have hr : 795/((m:ℝ)+1) ≤ 1+(794-m)/300 := (div_le_iff₀ (by positivity)).mpr
    (by nlinarith only [mul_nonneg (sub_nonneg.mpr hmU) (sub_nonneg.mpr hmR)])
  have hinner := v.inner_reciprocal_moment (by omega) (by linarith) ζ hζ
  have hlog : Real.log (1+a^2) ≤ Real.log b := Real.log_le_log (by positivity)
    (add_le_add_right (pow_le_pow_left₀ v.radius_pos.le ha 2) _)
  have hend : 794*Real.log b ≤ 2*(Real.log 795-1) := calc
    _ ≤ 794*(14298/1000000) := mul_le_mul_of_nonneg_left hlogb (by norm_num)
    _ ≤ 2*((20/3+1/100)-1) := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_right h795 1) (by norm_num)
  have hcut : (m:ℝ)*Real.log b ≤ 2*(Real.log ((m:ℝ)+1)-1) := by
    linear_combination hend + 2*hratio + 2*hr +
      mul_le_mul_of_nonneg_right hdec (sub_nonneg.mpr hmU)
  have hp : 0<(m:ℝ) := by linarith
  have hlt := mul_lt_mul_of_pos_left (show secondMoment (reciprocalFamily a ζ)-1+
    Real.log (1+a^2) < Real.log b by linarith only [hs,hlog]) hp
  exact hlt.not_ge (hcut.trans hinner)

/-- A lower bound on real reciprocal drift supplies both the endpoint decay and
the quadratic decay along the integration segment. This test retains the
actual signed primitive estimate at the median. -/
theorem EndpointViolation.small_drift_panel_test {m : ℕ} (hm : 299 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ) = (rootPoly z).derivative.roots)
    (T P : ℚ) (hT : 0 < T) (hP : 1/2 < P)
    (hY : (T:ℝ) ≤ (m:ℝ)*a^2*secondMoment (reciprocalFamily a ζ))
    (hdrift : (P:ℝ)*a*secondMoment (reciprocalFamily a ζ) ≤ (mean (reciprocalFamily a ζ)).re) :
    let s := secondMoment (reciprocalFamily a ζ)
    1 ≤ 1/(1+(T:ℝ)*((P:ℝ)-1/2)/32)^32 +
      (a+1/(((m:ℝ)+1)*a)+1/(m:ℝ)) + (integralPrice T (P-1/2) P:ℝ)/s := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let Y := (m:ℝ)*a^2*s
  let g := P-1/2
  let K := factorMean q a 1
  let J := jointProduct (fun k => z (i.succAbove k)) q
  let E := ‖(a:ℂ)*mean q*J‖
  have hm0 : 0<m := by omega
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm0
  have hap := v.radius_pos
  have hg : 0<g := sub_pos.mpr hP
  have hgR : 0<(g:ℝ) := Rat.cast_pos.mpr hg
  have hTr : 0<(T:ℝ) := Rat.cast_pos.mpr hT
  change (T:ℝ) ≤ Y at hY
  have hs : 0<s := pos_of_mul_pos_right (hTr.trans_le hY) (mul_nonneg hmR.le (sq_nonneg a))
  have hgd : (g:ℝ) = (P:ℝ)-1/2 := by dsimp [g]; push_cast; rfl
  have hβ := factorMean_sq_le_beta hm0 q a 1
  change K^2 ≤ beta a (mean q) s 1 at hβ
  have hμ : (P:ℝ)*a*s ≤ (mean q).re := hdrift
  have hμa := mul_le_mul_of_nonneg_left hμ hap.le
  have hgap : (g:ℝ)*(a^2*s) ≤ 1-K := by
    dsimp only [beta] at hβ
    rw [hgd]; nlinarith only [hβ,hμa,sq_nonneg (K-1)]
  have hp := endpoint_one_minus_power_le (factorMean_nonneg q a 1)
    (mul_nonneg hTr.le hgR.le) (show (T:ℝ)*g ≤ (m:ℝ)*(1-K) by
      have ht := mul_le_mul_of_nonneg_right hY hgR.le
      dsimp only [Y] at ht
      nlinarith only [ht,mul_le_mul_of_nonneg_left hgap hmR.le])
  let f := fun t : ℝ => Y*t*Real.exp (-(Y*(99/100)*t*max (g:ℝ) ((P:ℝ)-t/2)))
  have point (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      (s*a^2)*(t*directMajorant q a t) ≤ f t := by
    have h := v.profile_of_drift hm ζ hζ hgap (by nlinarith only [hμa] :
      (P:ℝ)*(a^2*s) ≤ a*(mean q).re) hgR.le ht
    change directMajorant q a t ≤ (m:ℝ)*Real.exp (-(Y*(99/100)*t*max (g:ℝ) ((P:ℝ)-t/2))) at h
    have hmul := mul_le_mul_of_nonneg_left h (mul_nonneg (mul_nonneg hs.le (sq_nonneg a)) ht.1)
    dsimp only [f,Y] at *
    linarith only [hmul]
  have hint := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (0:ℝ)≤1)
    (by exact (by unfold directMajorant; fun_prop : Continuous (fun t : ℝ => (s*a^2)*(t*directMajorant q a t))).intervalIntegrable _ _)
    ((by dsimp [f]; fun_prop : Continuous f).intervalIntegrable _ _) point
  rw [intervalIntegral.integral_const_mul] at hint
  have hpanel := integral_bound T g P hT hg Y hY
  change (∫ t in (0:ℝ)..1,f t) ≤ _ at hpanel
  have hrem : a^2*(∫ t in (0:ℝ)..1,t*directMajorant q a t) ≤ (integralPrice T g P:ℝ)/s :=
    (le_div_iff₀ hs).mpr (by linarith only [hint,hpanel])
  have htest := direct_integral_test hm0 q a J (physical_origin_identity z i v.mark_eq v.simple ζ hζ)
    (le_refl K) (le_refl E)
  push_cast at htest
  have hE := v.signed_core_radius hm0 ζ hζ
  change E ≤ _ at hE
  have hc := mul_le_of_le_one_left (show 0≤E from norm_nonneg _)
    (show (m:ℝ)/((m:ℝ)+1) ≤ 1 from (div_le_one (by positivity)).mpr (by linarith))
  rw [hgd] at hp
  change 1 ≤ _ + _ + (integralPrice T g P:ℝ)/s
  exact htest.trans (add_le_add (add_le_add hp (hc.trans hE)) hrem)

/-- The degree and radius enter the uniform drift bound only through the
logarithmic mass floor and the near-unit lower bound for the second moment. -/
theorem EndpointViolation.small_drift_lt_of_budget {m : ℕ} (hm : 299 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ) = (rootPoly z).derivative.roots)
    (A T P : ℚ) (hA : a ≤ (A:ℝ)) (hcap : A ≤ 6/25) (hT : 0<T)
    (hP : 1/2<P) (hmass : (T:ℝ) ≤ 2*(Real.log ((m:ℝ)+1)-1))
    (hbudget : 1/(1+T*(P-1/2)/32)^32 + (A+A/T+A^2/T) +
      integralPrice T (P-1/2) P/(1-A^2) < 1) :
    (mean (reciprocalFamily a ζ)).re < (P:ℝ)*a*secondMoment (reciprocalFamily a ζ) := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let Y := (m:ℝ)*a^2*s
  let H : ℝ := (integralPrice T (P-1/2) P:ℚ)
  have hm0 : 0<m := by omega
  have hmp : 0<(m:ℝ) := by exact_mod_cast hm0
  have hap := v.radius_pos
  have hAp := hap.trans_le hA
  have hTp : 0<(T:ℝ) := Rat.cast_pos.mpr hT
  have hAc : (A:ℝ) ≤ 6/25 := by simpa using (Rat.cast_le (K:=ℝ)).mpr hcap
  have hAsq := pow_le_pow_left₀ hap.le hA 2
  have hsA : 0<1-(A:ℝ)^2 := by nlinarith only [pow_le_pow_left₀ hAp.le hAc 2]
  have hs := (secondMoment_reciprocal_lt_one hm0 a ζ fun j => by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [← hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)).le
  change s ≤ 1 at hs
  have hinner := v.inner_reciprocal_moment (by omega) (hA.trans hAc) ζ hζ
  change _ ≤ (m:ℝ)*(s-1+Real.log (1+a^2)) at hinner
  have hlog := Real.log_le_sub_one_of_pos (show 0<1+a^2 by positivity)
  have hbase : (T:ℝ) ≤ (m:ℝ)*(s-1+a^2) := by
    nlinarith only [hmass,hinner,mul_le_mul_of_nonneg_left hlog hmp.le]
  have hsL : 1-(A:ℝ)^2≤s := by
    have hh := nonneg_of_mul_nonneg_right (hTp.le.trans hbase) hmp
    linarith only [hAsq,hh]
  have hY : (T:ℝ) ≤ Y := by
    dsimp [Y]
    nlinarith only [hbase,mul_nonneg hmp.le (mul_nonneg (sub_nonneg.mpr hs)
      (by linarith only [hsA,hAsq] : 0≤1-a^2))]
  have hma : (T:ℝ) ≤ (m:ℝ)*a^2 :=
    hY.trans (mul_le_of_le_one_right (mul_nonneg hmp.le (sq_nonneg a)) hs)
  have h1 : 1/(((m:ℝ)+1)*a) ≤ (A:ℝ)/T := by
    rw [div_le_div_iff₀ (by positivity) hTp]
    nlinarith only [hma,mul_le_mul_of_nonneg_right hA (mul_nonneg hmp.le hap.le),mul_nonneg hAp.le hap.le]
  have h2 : 1/(m:ℝ) ≤ (A:ℝ)^2/T := by
    rw [div_le_div_iff₀ hmp hTp]
    nlinarith only [hma,mul_le_mul_of_nonneg_left hAsq hmp.le]
  by_contra! hbad
  have htest := v.small_drift_panel_test hm ζ hζ T P hT hP hY hbad
  change 1 ≤ _+_+H/s at htest
  have hH : 0≤H := by
    have he := integral_bound T (P-1/2) P hT (sub_pos.mpr hP) Y hY
    apply le_trans _ he
    exact intervalIntegral.integral_nonneg (by norm_num) fun t ht =>
      mul_nonneg (mul_nonneg (hTp.le.trans hY) ht.1) (Real.exp_pos _).le
  have hcost : H/s ≤ H/(1-(A:ℝ)^2) := div_le_div_of_nonneg_left hH hsA hsL
  have hreal := (Rat.cast_lt (K:=ℝ)).mpr hbudget
  push_cast at hreal
  have hcore := add_le_add (add_le_add hA h1) h2
  exact hreal.not_ge (htest.trans (add_le_add (add_le_add_right hcore _) hcost))

/-- At degree 300 and above no violation in the radius-0.12 disk can
have normalized real reciprocal drift at least 69 percent. -/
theorem EndpointViolation.small_drift_lt_from300 {m : ℕ} (hm : 299 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : a ≤ 3/25) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ) = (rootPoly z).derivative.roots) :
    (mean (reciprocalFamily a ζ)).re < 69/100*a*secondMoment (reciprocalFamily a ζ) := by
  have hm' : 795≤m := by
    by_contra! h
    exact (v.three_twentyfifths_radius_gt_through795 hm (by omega)).not_ge ha
  have hmR : 795 ≤ (m:ℝ) := by exact_mod_cast hm'
  have hlog : 13 ≤ 2*Real.log ((m:ℝ)+1) := by
    rw [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,←Real.log_pow]
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    have h := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 13
    rw [←Real.exp_nat_mul] at h; norm_num at h
    nlinarith only [h,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤795) hmR 2,hmR]
  simpa only [Rat.cast_div,Rat.cast_ofNat] using v.small_drift_lt_of_budget hm ζ hζ (3/25) 11 (69/100) (by simpa using ha)
    (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith only [hlog]) (by decide +kernel)

/-- The same primitive test excludes the upper quarter of the normalized
real drift throughout the disk of radius one fifth. -/
theorem EndpointViolation.fifth_drift_lt_from300 {m : ℕ} (hm : 299 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : a ≤ 1/5) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ) = (rootPoly z).derivative.roots) :
    (mean (reciprocalFamily a ζ)).re < 3/4*a*secondMoment (reciprocalFamily a ζ) := by
  have hmR : 299 ≤ (m:ℝ) := by exact_mod_cast hm
  have hlog : 11 ≤ 2*Real.log ((m:ℝ)+1) := by
    rw [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,←Real.log_pow]
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    have h := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 11
    rw [←Real.exp_nat_mul] at h; norm_num at h
    nlinarith only [h,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤299) hmR 2,hmR]
  simpa only [Rat.cast_div,Rat.cast_ofNat] using v.small_drift_lt_of_budget hm ζ hζ (1/5) 9 (3/4) (by simpa using ha)
    (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith only [hlog]) (by decide +kernel)

end Borcea

