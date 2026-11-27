import Borcea.EndpointAngularIntegral
import Borcea.EndpointCompactShiftSharp

namespace Borcea
open BorceaVariance

/-- Choosing the chord's left vertex at drift divided by second moment
retains the second-moment gain in the endpoint gap. -/
theorem compact_moment_chord_general {m : ℕ} (hm : 0<m) (q : Fin m → ℂ)
    {a ε d r A : ℝ} (hd : 0<d) (hr : 0<r) (hrd : r*d ≤ 1)
    (hrs : r*secondMoment q ≤ d) (he : 0≤ε) (ha : r≤a-ε) (hra : r<a)
    (hA : a-r≤A) (hμ : d ≤ (mean q).re) (hend : factorMean q a 1≤1) :
    (∀ t ∈ Set.Icc (0:ℝ) 1, factorMean q (a-ε) t ≤ 1-(a-ε)*d/2*t ∨
      factorMean q (a-ε) t ≤ 1-ε*r*d/(2*A)) ∧
      factorMean q (a-ε) 1 ≤ 1-ε*r*d/(2*A) := by
  have ha0 := hr.trans hra
  have hAp := (sub_pos.mpr hra).trans_le hA
  have hs := QuadraticTangZhang.secondMoment_nonneg q
  have early (u : ℝ) (hu : 0≤u) (hur : u≤r) : factorMean q u 1 ≤ 1-u*d/2 := by
    have h1 := factorMean_sq_le_beta hm q u 1
    simp only [beta,one_pow,mul_one] at h1
    have hud := (mul_le_mul_of_nonneg_right hur hd.le).trans hrd
    have hus := (mul_le_mul_of_nonneg_right hur hs).trans hrs
    apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (by linarith : 0≤1-u*d/2)
    nlinarith only [h1,mul_le_mul_of_nonneg_left hμ hu,mul_le_mul_of_nonneg_left hus hu,sq_nonneg (u*d)]
  have hlow := early r hr.le le_rfl
  have late (u : ℝ) (hu : r≤u) (hu1 : u≤a-ε) :
      factorMean q u 1 ≤ 1-ε*r*d/(2*A) := by
    let θ := (a-u)/(a-r)
    have hD := sub_pos.mpr hra
    have ht0 : 0≤θ := div_nonneg (by linarith) hD.le
    have ht1 : θ≤1 := (div_le_one hD).mpr (by linarith)
    have heq : θ*(a-r)=a-u := div_mul_cancel₀ _ hD.ne'
    have hB := endpoint_factor_chord hm q r a θ ht0 ht1
    rw [show θ*r+(1-θ)*a=u by linarith only [heq]] at hB
    have hE : ε≤θ*A := by nlinarith only [hu1,heq,mul_le_mul_of_nonneg_left hA ht0]
    have hh : factorMean q u 1 ≤ 1-θ*r*d/2 := by
      nlinarith only [hB,mul_le_mul_of_nonneg_left hlow ht0,
        mul_le_mul_of_nonneg_left hend (sub_nonneg.mpr ht1)]
    apply hh.trans
    have hx : ε*r*d/(2*A) ≤ θ*r*d/2 := (div_le_iff₀ (by positivity)).mpr
      (by nlinarith only [mul_le_mul_of_nonneg_right hE (mul_nonneg hr.le hd.le)])
    linarith
  refine ⟨?_,late _ ha le_rfl⟩
  intro t ht
  rw [show factorMean q (a-ε) t = factorMean q ((a-ε)*t) 1 by simp [factorMean,Complex.ofReal_mul]]
  by_cases hb : (a-ε)*t ≤ r
  · exact Or.inl ((early _ (mul_nonneg (hr.le.trans ha) ht.1) hb).trans_eq (by ring))
  · exact Or.inr (late _ (le_of_not_ge hb) (mul_le_of_le_one_right (hr.le.trans ha) ht.2))

theorem compact_moment_chord {m : ℕ} (hm : 0<m) (q : Fin m → ℂ)
    {a ε d r : ℝ} (hd : 0<d) (hr : 0<r) (hrd : r*d ≤ 1)
    (hrs : r*secondMoment q ≤ d) (he : 0≤ε) (ha : r≤a-ε) (hra : r<a)
    (hμ : d ≤ (mean q).re) (hend : factorMean q a 1≤1) :
    (∀ t ∈ Set.Icc (0:ℝ) 1, factorMean q (a-ε) t ≤ 1-(a-ε)*d/2*t ∨
      factorMean q (a-ε) t ≤ 1-ε*r*d/(2*a)) ∧
      factorMean q (a-ε) 1 ≤ 1-ε*r*d/(2*a) :=
  compact_moment_chord_general hm q hd hr hrd hrs he ha hra (by linarith only [hr] : a-r≤a) hμ hend

/-- On the far side of the moment chord the linear gap grows with the
distance from the truncated endpoint. -/
theorem compact_sloped_integral_general {m : ℕ} (hm : 2≤m) (q : Fin m → ℂ) (hq : ∀j,‖q j‖≤1)
    {a h d r s A : ℝ} (ha : 0<a) (hh : 0<h) (hha : h≤a) (hd : 0<d) (hr : 0<r) (hs : 0<s)
    (hrs : r*s=d) (hsq : secondMoment q=s) (hrh : r≤h) (hra : r<a) (hrd : r*d≤1)
    (hA : a-r≤A) (hhA : h≤2*A) (hb1 : h*d/2≤1) (hdr : d≤(mean q).re) (hend : factorMean q a 1≤1) :
    let k := 1-(a-h)*r*d/(2*A)
    h^2*(∫ t in (0:ℝ)..1, t*directMajorant q h t) ≤
      4/((m:ℝ)*d^2)+(2*a*A*s/d^2)*k^(m-1) := by
  have hAp := (sub_pos.mpr hra).trans_le hA
  let b := h*d/2
  let c := h*r*d/(2*A)
  let k := 1-(a-h)*r*d/(2*A)
  have hmp : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have hc : 0<c := by dsimp only [c]; positivity
  have hc1 : c≤1 := by
    dsimp only [c]; rw [div_le_one (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hrd hh.le,hhA]
  have hb : 0<b := by dsimp [b]; positivity
  have hterminal := compact_moment_chord_general (by omega : 0<m) q (ε:=a-h) (d:=d) (r:=r)
    hd hr hrd (by rw [hsq,hrs]) (sub_nonneg.mpr hha) (by simpa only [sub_sub_cancel] using hrh) hra hA hdr hend
  rw [sub_sub_cancel] at hterminal
  have hk : 0≤k := (factorMean_nonneg q h 1).trans hterminal.2
  have hk1 : k≤1 := sub_le_self _ (div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hha) hr.le) hd.le) (by positivity))
  have hshape (t : ℝ) (ht : t∈Set.Icc 0 1) : factorMean q h t≤1-b*t ∨
      factorMean q h t≤k*(1-c*(1-t)) := by
    let u := h*t
    have h0 : 0≤u := mul_nonneg hh.le ht.1
    have huv : u≤h := mul_le_of_le_one_right hh.le ht.2
    have heq : factorMean q h t=factorMean q u 1 := by simp [factorMean,u,Complex.ofReal_mul]
    rw [heq]
    by_cases hu : u≤r
    · left
      have hB := factorMean_sq_le_beta (by omega : 0<m) q u 1
      simp only [beta,one_pow,mul_one,hsq] at hB
      have hud := (mul_le_mul_of_nonneg_right hu hd.le).trans hrd
      have hus := (mul_le_mul_of_nonneg_right hu hs.le).trans hrs.le
      rw [show 1-b*t=1-u*d/2 by dsimp only [b,u]; ring]
      apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (by linarith : 0≤1-u*d/2)
      nlinarith only [hB,mul_le_mul_of_nonneg_left hdr h0,mul_le_mul_of_nonneg_left hus h0,sq_nonneg (u*d)]
    · right
      have h := compact_moment_chord_general (by omega : 0<m) q (ε:=a-u) (d:=d) (r:=r)
        hd hr hrd (by rw [hsq,hrs]) (sub_nonneg.mpr (huv.trans hha))
        (by simpa only [sub_sub_cancel] using le_of_not_ge hu) hra hA hdr hend
      rw [sub_sub_cancel] at h
      apply h.2.trans
      have hlinear : 1-(a-u)*r*d/(2*A) = k-c*(1-t) := by dsimp only [k,c,u]; ring
      rw [hlinear]
      nlinarith only [mul_le_mul_of_nonneg_right hk1 (mul_nonneg hc.le (sub_nonneg.mpr ht.2))]
  have hI := endpoint_two_slope_integral hm q hq h hb hb1 hc hc1 hk hshape
  have hfirst : h^2*(1/(b^2*((m:ℝ)+1))) ≤ 4/((m:ℝ)*d^2) := by
    rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    dsimp only [b]; nlinarith only [sq_nonneg (h*d)]
  have heq : h^2/c = 2*A*h*s/d^2 := by
    dsimp only [c]; rw [←hrs]; field_simp
  have hlate : h^2*(k^(m-1)/c) ≤ (2*a*A*s/d^2)*k^(m-1) := by
    rw [show h^2*(k^(m-1)/c)=(h^2/c)*k^(m-1) by ring,heq]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hk _)
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    nlinarith only [mul_le_mul_of_nonneg_right hha (mul_nonneg hAp.le hs.le)]
  change h^2*(∫ t in (0:ℝ)..1, t*directMajorant q h t) ≤ 4/((m:ℝ)*d^2)+(2*a*A*s/d^2)*k^(m-1)
  nlinarith only [mul_le_mul_of_nonneg_left hI (sq_nonneg h),hfirst,hlate]

theorem compact_sloped_integral {m : ℕ} (hm : 2≤m) (q : Fin m → ℂ) (hq : ∀j,‖q j‖≤1)
    {a h d r s : ℝ} (ha : 0<a) (hh : 0<h) (hha : h≤a) (hd : 0<d) (hr : 0<r) (hs : 0<s)
    (hrs : r*s=d) (hsq : secondMoment q=s) (hrh : r≤h) (hra : r<a) (hrd : r*d≤1)
    (hb1 : h*d/2≤1) (hdr : d≤(mean q).re) (hend : factorMean q a 1≤1) :
    let k := 1-(a-h)*r*d/(2*a)
    h^2*(∫ t in (0:ℝ)..1, t*directMajorant q h t) ≤
      4/((m:ℝ)*d^2)+(2*a^2*s/d^2)*k^(m-1) := by
  simpa only [show 2*a*a=2*a^2 by ring] using compact_sloped_integral_general hm q hq ha hh hha hd hr hs hrs hsq hrh hra hrd
    (by linarith only [hr] : a-r≤a) (by linarith only [hha,ha]) hb1 hdr hend
end Borcea
