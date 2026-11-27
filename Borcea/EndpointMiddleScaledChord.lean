import Borcea.EndpointMiddleScaledPhysical

namespace Borcea.ScaledDrift
open BorceaVariance MeasureTheory Set

/-- On the first three drift lengths, interpolate the arithmetic mean
of the individual factors between its quadratic minimum and the endpoint. -/
theorem chord_point {m : ℕ} (hm : 0<m) (q : Fin m→ℂ) {a W X g u : ℝ}
    (hp : 0<a) (wp : 0<W) (xp : 0<X) (gp : 0<g) (hW : ∑j,‖q j‖^2=W)
    (hX : X^2=W) (hR : ∑j,(q j).re=g*X)
    (h6 : 6*(g/X)≤a) (energy : g^2≤m) (he : factorMean q a 1≤1)
    (hu : 0≤u) (h3 : u*X≤3*g) :
    directMajorant q u 1≤W*(3*Real.exp (-min (g*(u*X)/2) (3/10*g^2))) := by
  let r := g/X
  let d := g*X/(m:ℝ)
  have mp : 0<(m:ℝ) := by exact_mod_cast hm
  have rp : 0<r := div_pos gp xp
  have dp : 0<d := by dsimp only [d];positivity
  have rd : r*d=g^2/(m:ℝ) := by dsimp only [r,d];field_simp <;> ring
  have dμ : (mean q).re=d := by change (∑j,(q j).re)/(m:ℝ)=_;rw [hR]
  have ww := hW.symm.trans (sum_sq_eq_card_mul_secondMoment hm q)
  have rs : r*secondMoment q=d := by
    dsimp only [r,d];field_simp
    nlinarith only [ww,hX,congrArg (fun t : ℝ=>g*t) ww,congrArg (fun t : ℝ=>g*t) hX]
  have hx3 : u≤3*r := by
    apply (mul_le_mul_iff_left₀ xp).mp
    dsimp [r];rw [mul_assoc,div_mul_cancel₀ _ xp.ne'];exact h3
  have hh := compact_moment_chord_general hm q (a:=a) (ε:=a-3*r) dp rp
    (rd ▸ (div_le_one mp).mpr energy) rs.le (by linarith only [h6,rp] : 0≤a-3*r)
    (by linarith only [rp]) (by linarith only [h6,rp]) (le_refl _) dμ.ge he
  rw [sub_sub_cancel] at hh
  let t := u/(3*r)
  have t1 : t≤1 := (div_le_one (by positivity)).mpr hx3
  have t0 : 0≤t := div_nonneg hu (by positivity)
  have tr : 3*r*t=u := by dsimp [t];field_simp
  have ff : factorMean q (3*r) t=factorMean q u 1 := by
    unfold factorMean
    simp only [Complex.ofReal_one,mul_one,←Complex.ofReal_mul,tr]
  have hd := hh.1 t ⟨t0,t1⟩
  have mn : (m:ℝ)*d=g*X := by dsimp only [d]; field_simp
  have nn : (m:ℝ)*(r*d)=g^2 := by rw [rd];field_simp
  have gap : (m:ℝ)*(factorMean q u 1-1) ≤ -min (g*(u*X)/2) (3/10*g^2) := by
    rcases hd with h|h
    · rw [ff] at h
      have h' : factorMean q u 1≤1-u*d/2 := by nlinarith only [h,congrArg (fun z:ℝ=>z*d) tr]
      nlinarith only [mul_le_mul_of_nonneg_left h' mp.le,congrArg (fun z:ℝ=>z*u) mn,min_le_left (g*(u*X)/2) (3/10*g^2)]
    · rw [ff] at h
      have hg : 3/10*(r*d)≤(a-3*r)*r*d/(2*(a-r)) := by
        rw [le_div_iff₀ (by linarith only [rp,h6] : 0<2*(a-r))]
        nlinarith only [mul_le_mul_of_nonneg_right h6 (mul_nonneg rp.le dp.le)]
      nlinarith only [mul_le_mul_of_nonneg_left (by linarith only [h,hg] :
        factorMean q u 1≤1-3/10*(r*d)) mp.le,nn,min_le_right (g*(u*X)/2) (3/10*g^2)]
  have out := deleted_mean_exp hm q u 1
  rw [←ww] at out
  exact out.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr gap) (by norm_num)) wp.le)

def chordPanel (b : Box) (l h : ℚ) : ℚ :=
  if h≤3*b.lo then min (panel b l h) (priced 3 (min (b.lo*l/2) (3/10*b.lo^2)))
  else panel b l h

end Borcea.ScaledDrift
