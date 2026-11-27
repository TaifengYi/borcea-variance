import Borcea.EndpointSignedRemainder
import Borcea.AngularCovariance

namespace Borcea
open BorceaVariance MeasureTheory

/-- Normalized modulus of the cubic moment from the signed angular
certificate. Both bounds on the modulus apply on the same physical cell. -/
theorem endpoint_signed_cubic_modulus {m : ℕ} (q : Fin m → ℂ) (hq : ∀ j, ‖q j‖≤1)
    {μ c : ℂ} {s : ℝ} (hs : 0≤s) (hs1 : s≤1) (hc : ‖c‖≤1)
    (hμ : ∑j,q j=(m:ℂ)*μ) (hcq : ∑j,q j^2=(m:ℂ)*((s:ℂ)*c))
    (hW : ∑j,‖q j‖^2=(m:ℝ)*s) :
    ‖∑j,q j^3‖ ≤ (m:ℝ)*s*min 1 (‖μ‖*‖c‖+Real.sqrt (1-s*‖c‖^2)) := by
  have hm := Nat.cast_nonneg (α:=ℝ) m
  have hb : ‖(s:ℂ)*c‖=s*‖c‖ := by simp [Real.norm_of_nonneg hs]
  have hcs := (signed_probe_moments q μ ((s:ℂ)*c) s hμ hcq hW hq).1
  rw [hb] at hcs
  have hrad : 0≤1-s*‖c‖^2 := by
    have h2 := pow_le_pow_left₀ (norm_nonneg c) hc 2
    have hw := mul_le_mul_of_nonneg_left h2 hs
    nlinarith only [hw,hs1]
  have hvar : 0≤s-(s*‖c‖)^2 := by
    nlinarith only [mul_nonneg hs hrad]
  have hw := mul_nonneg (sq_nonneg (m:ℝ)) (mul_nonneg (sq_nonneg ‖μ‖) hvar)
  let C := (m:ℂ)*μ*((s:ℂ)*c)
  let X := ∑j,q j^3
  have he : ‖X-C‖ ≤ (m:ℝ)*s*Real.sqrt (1-s*‖c‖^2) := by
    apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (by positivity)
    rw [mul_pow,Real.sq_sqrt hrad]
    nlinarith only [hcs,hw]
  have hC : ‖C‖=(m:ℝ)*s*(‖μ‖*‖c‖) := by dsimp only [C]; rw [norm_mul,norm_mul,hb,Complex.norm_natCast]; ring
  have ht := norm_add_le (X-C) C
  rw [sub_add_cancel,hC] at ht
  have hsimple : ‖∑j,q j^3‖≤∑j,‖q j‖^2 := (norm_sum_le (s:=Finset.univ) (fun j => q j^3)).trans
    (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => by rw [norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg _) (hq j) (by decide : 2≤3)))
  rw [hW] at hsimple
  rw [mul_min_of_nonneg _ _ (mul_nonneg hm hs)]
  exact le_min (by simpa [X] using hsimple) (by change ‖X‖≤_; nlinarith only [he,ht])

/-- The directed time-bin majorant may use bounds on both signed
moments and a lower bound on the real cubic moment. -/
theorem endpoint_signed_moderate_remainder {m : ℕ} (q : Fin m → ℂ) (hq : ∀j, ‖q j‖≤1)
    {a W U ρ K C D : ℝ} (ha : 0≤a) (ha1 : a<1)
    (hW : ∑ j,‖q j‖^2=W) (hU : ∑ j,(q j).im^2=W*U)
    (hρ : ∑ j,(q j).re=a*W*ρ) (hK : W*K≤∑j,(q j^3).re)
    (hC : ‖∑j,(q j)^2‖≤W*C) (hD : ‖∑j,(q j)^3‖≤W*D)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (h : ∀t∈Set.Ioc (0:ℝ) 1, t*Real.exp (-(a^2*W)*
      (ρ*t+(1/2-U)*t^2+(a/3)*K*t^3-a^2*t^4/(4*(1-a))))*
      (W*(C+a*t*D+(a*t)^2/(1-a*t)))≤f t) :
    ‖originRemainder q a‖ ≤ a^2*(∫ t in (0:ℝ)..1,f t) := by
  apply endpoint_signed_remainder q hq ha ha1 hf
  intro t ht
  let u := a*t
  have hu : 0≤u := mul_nonneg ha ht.1.le
  have hu1 : u<1 := (mul_le_of_le_one_right ha ht.2).trans_lt ha1
  have hw : 0≤W := hW ▸ Finset.sum_nonneg (fun j _ => sq_nonneg ‖q j‖)
  let P := ρ*t+(1/2-U)*t^2+(a/3)*K*t^3-a^2*t^4/(4*(1-a))
  have hp : ‖originProduct q a t‖ ≤ Real.exp (-(a^2*W)*P) := by
    have he := endpoint_signed_cubic_scaled q hq ha ha1 ht.1.le ht.2 hW hU hρ hK
    have hB : 0<‖∏j,(1-(u:ℂ)*q j)‖ := by
      refine norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mpr ?_)
      intro j _ hv
      have he' : (u:ℂ)*q j=1 := by linear_combination -hv
      have hn : ‖(u:ℂ)*q j‖≤u := by rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hu]; exact mul_le_of_le_one_right hu (hq j)
      rw [he',norm_one] at hn; linarith
    have h' : Real.log ‖∏j,(1-(u:ℂ)*q j)‖≤-(a^2*W)*P := by dsimp only [P,u]; linarith only [he]
    have h'' := Real.exp_le_exp.mpr h'
    rw [Real.exp_log hB] at h''
    simpa only [u,Complex.ofReal_mul,originProduct,QuadraticTangZhang.originProduct] using h''
  have hcoef : ‖∑j,q j^2‖+u*‖∑j,q j^3‖+(u^2/(1-u))*W ≤ W*(C+u*D+u^2/(1-u)) := by
    nlinarith only [hC,mul_le_mul_of_nonneg_left hD hu]
  rw [hW]
  have hd : 0≤u^2/(1-u) := div_nonneg (sq_nonneg _) (sub_nonneg.mpr hu1.le)
  have hnn : 0≤‖∑j,q j^2‖+u*‖∑j,q j^3‖+u^2/(1-u)*W := by positivity
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hp ht.1.le) hcoef hnn (mul_nonneg ht.1.le (Real.exp_pos _).le)).trans (h t ht)

end Borcea
