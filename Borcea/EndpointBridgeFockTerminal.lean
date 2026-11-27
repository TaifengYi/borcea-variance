import Borcea.EndpointBridgeFockPrefix
import Borcea.EndpointTenthFockCell

namespace Borcea.CompactFock
open BorceaVariance SmallMassGrid FiniteCells
open scoped ComplexConjugate

def probeCost (E P W N : ℚ) := posExp E*TenthFockGrid.pick P W/N

theorem probe_cost_bound {e p w n : ℝ} {E P W N : ℚ} (hE : E<256) (he : e≤E)
    (hp0 : 0≤p) (hp : p≤P) (hw0 : 0≤w) (hw : w≤W) (hN : 0<(N:ℝ)) (hn : (N:ℝ)≤n) :
    Real.exp e*probePick p w/n≤(probeCost E P W N:ℝ) := by
  have hy := (Real.exp_le_exp.mpr he).trans (posExp_sound E hE)
  have hf := probePick_mono hp0 hw0 hp hw
  have hpos := probePick_majorizes hp0 hw0 (by norm_num : (0:ℝ)≤1)
  norm_num at hpos
  have hge := hw0.trans hpos
  have hprod := mul_le_mul hy hf hge ((Real.exp_pos e).le.trans hy)
  apply (div_le_div₀ ((mul_nonneg (Real.exp_pos _).le hge).trans hprod) hprod hN hn).trans_eq
  simp only [probeCost,Rat.cast_div,Rat.cast_mul,cast_pick]

def ordinaryExponent (l A U t k : ℚ) := 1-l*t+k*A+U*((1-t)^2+k^2)/2

def ordinaryCost (l A N t k : ℚ) (X R B : Interval) :=
  probeCost (ordinaryExponent l A X.hi t k) (TenthFockCells.amplitude X R B (QuarticEndpoint.I.pt t)).hi (t/k) N

theorem signed_ordinary_cost {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (μ : ℂ) {l A N t k : ℚ} {X R B : Interval} (hℓ : (l:ℝ)≤a) (ha : a≤A)
    (hA : (A:ℝ)≤1) (hN : 0<(N:ℝ)) (hn : (N:ℝ)≤(m:ℝ)+1)
    (hX : X.Contains ((m:ℝ)*a^2)) (hR : R.Contains (μ.re/a)) (hB : B.Contains (μ.im/a))
    (ht : 0≤(t:ℝ)) (ht1 : (t:ℝ)≤1) (hk : 0<(k:ℝ))
    (hD : (A:ℝ)*(1-t+k)≤6/25) (hE : ordinaryExponent l A X.hi t k<256) :
    signedTerm z a μ t≤(ordinaryCost l A N t k X R B:ℝ) := by
  let M := (m:ℝ)*a^2
  let γ := μ/(a:ℂ)
  have hap := v.radius_pos
  have h := v.compact_ordinary_fock_scaled (by omega) (ha.trans hA) ht ht1 hk
    ((mul_le_mul_of_nonneg_right ha (by linarith only [ht1,hk] : 0≤1-(t:ℝ)+k)).trans hD) γ
  dsimp only at h
  rw [mul_assoc (m:ℂ) (a:ℂ) γ,show (a:ℂ)*γ=μ by dsimp [γ];field_simp [Complex.ofReal_ne_zero.mpr hap.ne']] at h
  let C := (1:ℂ)+(M:ℂ)*((t:ℝ):ℂ)*(γ-((1-(t:ℝ):ℝ):ℂ))
  have he : 1-a*(t:ℝ)+(k:ℝ)*a+M*((1-(t:ℝ))^2+(k:ℝ)^2)/2 ≤
      (ordinaryExponent l A X.hi t k:ℝ) := by
    simp only [ordinaryExponent,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_sub,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat]
    nlinarith only [mul_le_mul_of_nonneg_right hℓ ht,mul_le_mul_of_nonneg_left ha hk.le,
      mul_le_mul_of_nonneg_right hX.2 (show 0≤(1-(t:ℝ))^2+(k:ℝ)^2 by positivity)]
  have hγr : γ.re=μ.re/a := by simp [γ,Complex.div_re];field_simp [hap.ne']
  have hγi : γ.im=μ.im/a := by simp [γ,Complex.div_im];field_simp [hap.ne']
  have hone : (QuarticEndpoint.I.pt 1).Contains (1:ℝ) := by simpa using QuarticEndpoint.I.pt_mem 1
  have htt := QuarticEndpoint.I.pt_mem t
  have hpr := QuarticEndpoint.I.mul_mem hX htt
  have hRe := QuarticEndpoint.I.add_mem hone (QuarticEndpoint.I.mul_mem hpr (QuarticEndpoint.I.add_mem (QuarticEndpoint.I.sub_mem hR hone) htt))
  have hIm := QuarticEndpoint.I.mul_mem hpr hB
  have hlin : ‖C‖≤((TenthFockCells.amplitude X R B (QuarticEndpoint.I.pt t)).hi:ℝ) := by
    apply (QuarticEndpoint.I.mag_mem (z:=⟨_,_⟩) (a:=C) ⟨?_,?_⟩).2
    · convert hRe using 1
      simp only [C,Complex.add_re,Complex.one_re,Complex.mul_re,Complex.mul_im,Complex.sub_re,
        Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,add_zero,sub_zero,hγr]
      ring
    · convert hIm using 1
      simp only [C,Complex.add_im,Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.sub_im,
        Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,add_zero,zero_add,sub_zero,hγi]
      rfl
  exact h.trans (probe_cost_bound hE he (norm_nonneg C) hlin (div_nonneg ht hk.le)
    (by push_cast; rfl) hN hn)

end Borcea.CompactFock
