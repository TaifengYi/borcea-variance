import Borcea.EndpointMiddleScaledPanels
import Borcea.EndpointMiddleFloor5000
import Borcea.EndpointMiddlePositiveEnergy300

namespace Borcea.ScaledDrift
open BorceaVariance MeasureTheory Set

/-- The time mesh is clipped at the physical marked radius. Scaling by
the square root of the energy makes its first-moment weights independent
of the degree. -/
theorem integral_bound {m : ℕ} (hm : 0<m) (q : Fin m→ℂ) (hq : ∀j, ‖q j‖≤1)
    (b : Box) {W R X a : ℝ} (hW : ∑j,‖q j‖^2=W) (hR : ∑j,(q j).re=R)
    (hJ : (∑j,(q j).im^2)≤(b.imag:ℝ)*W) (hx : X^2=W)
    (hr : 0<(b.root:ℝ)) (hrX : (b.root:ℝ)≤X)
    (hg : (5/2)/(b.root:ℝ)≤(b.lo:ℝ)) (hgl : (b.lo:ℝ)*X≤R) (hgu : R≤(b.hi:ℝ)*X)
    (ha : 0≤a) (ha6 : a≤6) (hf : ∀u,0≤u → u≤a → (∑j,‖1-(u:ℂ)*q j‖)≤m) :
    (∫u in (0:ℝ)..min a (20/X),u*directMajorant q u 1)≤(price b:ℝ) := by
  let p (j : ℕ) := min a ((node j:ℝ)/X)
  let G (u : ℝ) := u*directMajorant q u 1
  have hc : Continuous G := by dsimp [G,directMajorant]; fun_prop
  have S := intervalIntegral.sum_integral_adjacent_intervals (a:=p) (n:=160)
    (fun j _ => hc.intervalIntegrable (p j) (p (j+1)) (μ:=volume))
  have h0 : p 0=0 := by simp [p,node,min_eq_right ha]
  have h1 : p 160=min a (20/X) := by norm_num [p,node]
  have xx := hr.trans_le hrX
  have hw : 0≤W := hx ▸ sq_nonneg X
  rw [h0,h1] at S
  change (∫u in (0:ℝ)..min a (20/X),G u)≤(price b:ℝ)
  rw [←S,price,Rat.cast_sum]
  apply Finset.sum_le_sum
  intro j _
  let l : ℝ := (node j:ℝ)
  let h : ℝ := (node (j+1):ℝ)
  let P : ℝ := (panel b (node j) (node (j+1)):ℝ)
  have hl : 0≤l := by dsimp [l,node]; push_cast; positivity
  have hle : l≤h := by dsimp [l,h,node]; push_cast; linarith
  have hp : 0≤P := (Rat.cast_nonneg (K:=ℝ)).mpr (panel_nonneg b _ _)
  have p01 : p j≤p (j+1) := min_le_min_left _ (div_le_div_of_nonneg_right hle xx.le)
  have p0 : 0≤p j := le_min ha (div_nonneg hl xx.le)
  change _≤((((node (j+1))^2-(node j)^2)/2*panel b (node j) (node (j+1)):ℚ):ℝ)
  simp only [Rat.cast_mul,Rat.cast_div,Rat.cast_sub,Rat.cast_pow,Rat.cast_ofNat]
  change _≤(h^2-l^2)/2*P
  by_cases done : a≤l/X
  · have nj : p j=a := min_eq_left done
    have nj' : p (j+1)=a := min_eq_left (done.trans (div_le_div_of_nonneg_right hle xx.le))
    rw [nj,nj',intervalIntegral.integral_same]
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hl hle 2)) (by norm_num)) hp
  have nj : p j=l/X := min_eq_right (le_of_not_ge done)
  have hu' : p (j+1)*X≤h := (le_div_iff₀ xx).mp (min_le_right _ _)
  have d (u : ℝ) (hu : u∈Icc (p j) (p (j+1))) : G u≤u*(W*P) := by
    have hu0 := p0.trans hu.1
    have hua := hu.2.trans (min_le_left _ _)
    apply mul_le_mul_of_nonneg_left _ hu0
    apply panel_sound hm q hq b hW hR hJ hx hr hrX hg hgl hgu _ _ hl
      ((div_le_iff₀ xx).mp (nj ▸ hu.1)) ((mul_le_mul_of_nonneg_right hu.2 xx.le).trans hu')
      hu0 (hua.trans ha6) (hf _ hu0 hua)
  have ih := intervalIntegral.integral_mono_on (μ:=volume) p01
    (hc.intervalIntegrable _ _) ((continuous_id.mul_const (W*P)).intervalIntegrable _ _) d
  simp only [intervalIntegral.integral_mul_const,id_eq,integral_id] at ih
  have hh := pow_le_pow_left₀ (mul_nonneg (p0.trans p01) xx.le) hu' 2
  have hll : p j*X=l := nj ▸ div_mul_cancel₀ _ xx.ne'
  have sq : ((p (j+1))^2-(p j)^2)*W≤h^2-l^2 := by
    nlinarith only [hh,congrArg (fun t:ℝ=>t^2) hll,congrArg (fun t:ℝ=>((p (j+1))^2-(p j)^2)*t) hx]
  exact ih.trans (by nlinarith only [mul_le_mul_of_nonneg_right sq hp])

theorem excludes {m : ℕ} (hm : 5000≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (ha6 : a≤6)
    (scale : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ))
    (b : Box) {X : ℝ} (hx : X^2=∑j,‖reciprocalFamily a ζ j‖^2)
    (hr : 0<(b.root:ℝ)) (hrX : (b.root:ℝ)≤X)
    (hg : (5/2)/(b.root:ℝ)≤(b.lo:ℝ))
    (hgl : (b.lo:ℝ)*X≤∑j,(reciprocalFamily a ζ j).re)
    (hgu : (∑j,(reciprocalFamily a ζ j).re)≤(b.hi:ℝ)*X)
    (hG : (b.hi:ℝ)≤53/10)
    (hJ : (∑j,(reciprocalFamily a ζ j).im^2)≤(b.imag:ℝ)*(∑j,‖reciprocalFamily a ζ j‖^2))
    (test : price b≤81/100) : False := by
  let q := reciprocalFamily a ζ
  let W := ∑j,‖q j‖^2
  let R := ∑j,(q j).re
  let c := min a (20/X)
  have hm0 : 0<m := by omega
  have hp : 0<a := v.radius_pos
  have hX := hr.trans_le hrX
  have hq j : ‖q j‖≤1 := by
    have hj : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    change ‖((a:ℂ)-ζ j)⁻¹‖≤1
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (by simpa only [v.mark_eq,dist_eq_norm] using (v.outside _ (Polynomial.isRoot_of_mem_roots hj)).le)
  have sh := integral_bound hm0 q hq b rfl rfl hJ hx hr hrX hg hgl hgu hp.le ha6 (fun u h0 h1=>v.segment_factor_budget hm0 ζ hζ h0 h1)
  change (∫u in (0:ℝ)..c,u*directMajorant q u 1)≤(price b:ℝ) at sh
  have hc : Continuous (fun u : ℝ=>u*directMajorant q u 1) := by unfold directMajorant;fun_prop
  have cost := v.middle_five_thousand_cost hm ζ hζ ha ha6 scale
  change _≤∫u in (0:ℝ)..a,u*directMajorant q u 1 at cost
  rw [←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 c) (hc.intervalIntegrable c a)] at cost
  have late : (∫u in c..a,u*directMajorant q u 1)≤1/100 := by
    rcases le_total a (20/X) with e|e
    · rw [show c=a from min_eq_left e]; simp
    have ce : c=20/X := min_eq_right e
    have cX : c*X=20 := by rw [ce,div_mul_cancel₀ _ hX.ne']
    have bw : 3*R≤c*W := by
      change R≤(b.hi:ℝ)*X at hgu
      change X^2=W at hx
      nlinarith only [hgu,mul_le_mul_of_nonneg_right hG hX.le,congrArg (fun t:ℝ=>t*X) cX,congrArg (fun t:ℝ=>c*t) hx,hX.le]
    have cc : 400≤W*c^2 := by
      change X^2=W at hx
      nlinarith only [congrArg (fun t:ℝ=>t^2) cX,congrArg (fun t:ℝ=>c^2*t) hx]
    have T := v.middle_positive_tail_three hm0 ζ hζ ha6 (b:=c) (by rw [ce];positivity)
      (min_le_left _ _) bw (Or.inr cc)
    have E : (6300:ℝ)≤Real.exp (400/42) := by
      have H := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤27/10)
        (by linarith only [Real.exp_one_gt_d9] : 27/10≤Real.exp 1) 9
      rw [←Real.exp_nat_mul] at H
      norm_num at H
      exact (by linarith only [H] : (6300:ℝ)≤Real.exp 9).trans (Real.exp_le_exp.mpr (by norm_num))
    apply T.trans
    rw [show (-400/42:ℝ)=-(400/42) by ring,Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith only [E]
  have pt : (price b:ℝ)≤81/100 := by simpa only [Rat.cast_div,Rat.cast_ofNat] using ((Rat.cast_le (K:=ℝ)).mpr test)
  linarith only [sh,late,cost,pt]

end Borcea.ScaledDrift
