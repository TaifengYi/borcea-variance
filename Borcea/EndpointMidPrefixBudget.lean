import Borcea.EndpointMidDecay
import Borcea.EndpointMidPlanesA
import Borcea.EndpointMidPlanesB

namespace Borcea.EndpointShape.MidPlanes
open BorceaVariance MeasureTheory

noncomputable def size (p : ℕ) (l h : ℝ) := (h^(p+1)-l^(p+1))/(p+1)

theorem slice {m : ℕ} (q : Fin m→ℂ) (p : ℕ) {a C l h E : ℝ} (an : 0≤a)
    (ln : 0≤l) (lh : l≤h) (En : 0≤E) (cap : a^(p+1)*secondMoment q≤C)
    (point : ∀t∈Set.Icc l h,directMajorant q a t≤secondMoment q*E) :
    a^(p+1)*(∫t in l..h,t^p*directMajorant q a t)≤C*(E*size p l h) := by
  have I := intervalIntegral.integral_mono_on (μ:=volume) lh
    ((by unfold directMajorant;fun_prop : Continuous (fun t:ℝ=>t^p*directMajorant q a t)).intervalIntegrable _ _)
    (((continuous_id.pow p).mul_const (secondMoment q*E)).intervalIntegrable _ _)
    (fun t ht=>mul_le_mul_of_nonneg_left (point t ht) (pow_nonneg (ln.trans ht.1) p))
  simp only [Pi.pow_apply,id_eq,intervalIntegral.integral_mul_const,integral_pow] at I
  have L : 0≤size p l h := div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ln lh _)) (by positivity)
  have H := mul_le_mul_of_nonneg_left I (pow_nonneg an (p+1))
  change _≤a^(p+1)*(size p l h*(secondMoment q*E)) at H
  nlinarith only [H,mul_le_mul_of_nonneg_right cap (mul_nonneg En L)]

noncomputable def prefixPrice (p : ℕ) : ℝ :=
  42/100*size p (1/4) (5/16)+22/1000*size p (5/16) (1/2)+1/1000*size p (1/2) (9/10)

theorem prefix_budget {m : ℕ} (hm : 299≤m) {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ}
    (v : EndpointViolation z i a) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (al : 3/2≤a) (au : a≤9/4) (p : ℕ) {C : ℝ}
    (cap : a^(p+1)*secondMoment (reciprocalFamily a ζ)≤C) :
    let q := reciprocalFamily a ζ
    a^(p+1)*(∫t in (1/4:ℝ)..9/10,t^p*directMajorant q a t)≤C*prefixPrice p := by
  intro q
  have mm : 299≤(m:ℝ) := by exact_mod_cast hm
  have rr : ((3/2:ℚ):ℝ)≤a := by norm_num;exact al
  have uu : a≤((9/4:ℚ):ℝ) := by norm_num;exact au
  have first := slice q p v.radius_pos.le (by norm_num : (0:ℝ)≤1/4)
    (by norm_num : (1/4:ℝ)≤5/16) (by norm_num : (0:ℝ)≤42/100) cap (by
      intro t ht
      apply point_budget coverA1 hm v ζ hζ rr uu (by norm_num; exact ht.1) (by norm_num;exact ht.2) (d:=45)
      · norm_num;linarith only [mm]
      · apply degree_price hm (by norm_num) (by norm_num)
        exact base_price 6 (by norm_num) (by norm_num) (by norm_num))
  have second := slice q p v.radius_pos.le (by norm_num : (0:ℝ)≤5/16)
    (by norm_num : (5/16:ℝ)≤1/2) (by norm_num : (0:ℝ)≤22/1000) cap (by
      intro t ht
      apply point_budget coverA2 hm v ζ hζ rr uu (by norm_num;exact ht.1) (by norm_num;exact ht.2) (d:=31)
      · norm_num;linarith only [mm]
      · apply degree_price hm (by norm_num) (by norm_num)
        exact base_price 9 (by norm_num) (by norm_num) (by norm_num))
  have third := slice q p v.radius_pos.le (by norm_num : (0:ℝ)≤1/2)
    (by norm_num : (1/2:ℝ)≤9/10) (by norm_num : (0:ℝ)≤1/1000) cap (by
      intro t ht
      apply point_budget coverB hm v ζ hζ rr uu (by norm_num;exact ht.1) (by norm_num;exact ht.2) (d:=21)
      · norm_num;linarith only [mm]
      · apply degree_price hm (by norm_num) (by norm_num)
        exact base_price 14 (by norm_num) (by norm_num) (by norm_num))
  have c : Continuous (fun t:ℝ=>t^p*directMajorant q a t) := by unfold directMajorant;fun_prop
  rw [←intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable (μ:=volume) (1/4) (1/2))
    (c.intervalIntegrable _ (9/10)),←intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable (μ:=volume) (1/4) (5/16)) (c.intervalIntegrable _ (1/2))]
  dsimp only [prefixPrice]
  linarith only [first,second,third]

end Borcea.EndpointShape.MidPlanes
