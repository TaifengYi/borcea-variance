import Borcea.EndpointTenthFockCell
import Borcea.EndpointTenthFockReplay

namespace Borcea.TenthFockCells
open FiniteCells


private theorem cast_pick (L W : ℚ) : (pick L W:ℝ)=probePick (L:ℝ) (W:ℝ) := by
  unfold pick probePick
  split_ifs with h h' h' <;> try (push_cast; rfl)
  · exact (h' (by exact_mod_cast h)).elim
  · exact (h (by exact_mod_cast h')).elim

private theorem amplitude_upper {X R B T : Itv} {M r b t : ℝ} (hm : X.Contains M)
    (hr : R.Contains r) (hb : B.Contains b) (ht : T.Contains t) :
    Real.sqrt ((1+M*t*(r-1+t))^2+(M*t*b)^2) ≤ ((amplitude X R B T).hi:ℝ) := by
  let z : ℂ := ⟨1+M*t*(r-1+t),M*t*b⟩
  have hone : (QuarticEndpoint.I.pt 1).Contains (1:ℝ) := by simpa using QuarticEndpoint.I.pt_mem 1
  have hprod := QuarticEndpoint.I.mul_mem hm ht
  have hz : (QuarticEndpoint.I.CBox.mk (QuarticEndpoint.I.add (QuarticEndpoint.I.pt 1) (QuarticEndpoint.I.mul (QuarticEndpoint.I.mul X T) (QuarticEndpoint.I.add (QuarticEndpoint.I.sub R (QuarticEndpoint.I.pt 1)) T)))
      (QuarticEndpoint.I.mul (QuarticEndpoint.I.mul X T) B)).Contains z :=
    ⟨QuarticEndpoint.I.add_mem hone (QuarticEndpoint.I.mul_mem hprod (QuarticEndpoint.I.add_mem (QuarticEndpoint.I.sub_mem hr hone) ht)),QuarticEndpoint.I.mul_mem hprod hb⟩
  have hh := (QuarticEndpoint.I.mag_mem hz).2
  change ‖z‖≤((amplitude X R B T).hi:ℝ) at hh
  simpa only [Complex.norm_def,Complex.normSq_apply,z,pow_two] using hh

private theorem probe_upper {X R B T : Itv} {M r b t : ℝ} (hm : X.Contains M)
    (hr : R.Contains r) (hb : B.Contains b) (ht : T.Contains t)
    (hX0 : 0<X.lo) (hT0 : 0≤T.lo) (hT1 : T.hi≤1) {k : ℚ} (hk : 0<k)
    (hE : probeExponent X T k<16384) :
    Real.exp (1+(k:ℝ)/10+M*((1-t)^2+(k:ℝ)^2)/2)*
      probePick (Real.sqrt ((1+M*t*(r-1+t))^2+(M*t*b)^2)) (t/k)/(100*M) ≤
      (probe X R B T k:ℝ) := by
  have hL : 0<(X.lo:ℝ) := Rat.cast_pos.mpr hX0
  have h02 : 0≤(T.lo:ℝ) := Rat.cast_nonneg.mpr hT0
  have h11 : (T.hi:ℝ)≤1 := by exact_mod_cast hT1
  have hkr : 0<(k:ℝ) := Rat.cast_pos.mpr hk
  have h0 := h02.trans ht.1
  have h1 := ht.2.trans h11
  have hm0 := hL.trans_le hm.1
  have he : 1+(k:ℝ)/10+M*((1-t)^2+(k:ℝ)^2)/2 ≤ (probeExponent X T k:ℝ) := by
    simp only [probeExponent,Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_one,Rat.cast_ofNat,
      Rat.cast_sub,Rat.cast_pow]
    have hs := pow_le_pow_left₀ (sub_nonneg.mpr h1) (sub_le_sub_left ht.1 1) 2
    nlinarith only [mul_le_mul hm.2 (add_le_add_left hs ((k:ℝ)^2)) (by positivity) (hm0.le.trans hm.2)]
  have hex := (Real.exp_le_exp.mpr he).trans (expUpper_sound _ hE)
  have hamp := amplitude_upper hm hr hb ht
  have hpk := probePick_mono (Real.sqrt_nonneg _) (div_nonneg h0 hkr.le) hamp
    (div_le_div_of_nonneg_right ht.2 hkr.le)
  have hpk0 : 0≤probePick (Real.sqrt ((1+M*t*(r-1+t))^2+(M*t*b)^2)) (t/k) := by
    have hh := probePick_majorizes (Real.sqrt_nonneg ((1+M*t*(r-1+t))^2+(M*t*b)^2))
      (div_nonneg h0 hkr.le) (by norm_num : (0:ℝ)≤1)
    norm_num at hh
    exact (div_nonneg h0 hkr.le).trans hh
  have hprod := mul_le_mul hex hpk hpk0 ((Real.exp_pos _).le.trans hex)
  have hge := mul_nonneg (Real.exp_pos (1+(k:ℝ)/10+M*((1-t)^2+(k:ℝ)^2)/2)).le hpk0
  have hdiv := div_le_div₀ (hge.trans hprod) hprod (mul_pos (by norm_num : (0:ℝ)<100) hL)
    (mul_le_mul_of_nonneg_left hm.1 (by norm_num : (0:ℝ)≤100))
  simpa only [probe,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,cast_pick,Rat.cast_div] using hdiv

theorem ordinary_panel {M j t : ℝ} (w : TenthFockReplay M j) {X T : Itv}
    (hm : X.Contains M) (ht : T.Contains t) (hX0 : 0<X.lo) (hT0 : 0≤T.lo)
    (hT1 : T.hi≤1) {k : ℚ} (hk : 0<k) (hk1 : k≤7/5)
    (hE : probeExponent X T k<16384) :
    w.f t≤(probe X (QuarticEndpoint.I.pt 0) (QuarticEndpoint.I.pt 0) T k:ℝ) := by
  have hkr : 0<(k:ℝ) := Rat.cast_pos.mpr hk
  have hku : (k:ℝ)≤7/5 := by simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hk1
  have ht0 : 0≤t := (Rat.cast_nonneg.mpr hT0).trans ht.1
  have ht1 : t≤1 := ht.2.trans (by exact_mod_cast hT1)
  have hzero : (QuarticEndpoint.I.pt 0).Contains (0:ℝ) := by simpa using QuarticEndpoint.I.pt_mem 0
  have hh := probe_upper hm hzero hzero ht hX0 hT0 hT1 hk hE
  have hs : Real.sqrt ((1+M*t*(0-1+t))^2+(M*t*0)^2)=|1-M*t*(1-t)| := by
    rw [show 1+M*t*(0-1+t)=1-M*t*(1-t) by ring]
    simp [Real.sqrt_sq_eq_abs]
  rw [hs] at hh
  exact (w.ordinary_fock t ⟨ht0,ht1⟩ k hkr hku).trans hh

theorem signed_panel {M j t : ℝ} (w : TenthFockReplay M j) {X J T : Itv}
    (hm : X.Contains M) (hj : J.Contains j) (ht : T.Contains t)
    (hX0 : 0<X.lo) (hT0 : 0≤T.lo) (hT1 : T.hi≤1) {k : ℚ} (hk : 0<k) (hk1 : k≤7/5)
    (hE : probeExponent X T k<16384) :
    w.signed t≤(probe X (realDrift J) (imagDrift X J) T k:ℝ) := by
  have hkr : 0<(k:ℝ) := Rat.cast_pos.mpr hk
  have hku : (k:ℝ)≤7/5 := by simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hk1
  have ht0 : 0≤t := (Rat.cast_nonneg.mpr hT0).trans ht.1
  have ht1 : t≤1 := ht.2.trans (by exact_mod_cast hT1)
  have hmpos : 0<M := (Rat.cast_pos.mpr hX0).trans_le hm.1
  have hr : (realDrift J).Contains w.ρ := by
    simp only [realDrift,Interval.Contains,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat]
    exact ⟨(mul_le_mul_of_nonneg_right hj.1 (by norm_num)).trans w.real_lower,w.real_upper⟩
  have hb : (imagDrift X J).Contains w.b := by
    simp only [imagDrift,Interval.Contains,Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero]
    exact ⟨w.imag_nonneg,w.imag_upper.trans (by
      linarith only [hj.2,div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2) hmpos hm.2])⟩
  exact (w.signed_fock t ⟨ht0,ht1⟩ k hkr hku).trans (probe_upper hm hr hb ht hX0 hT0 hT1 hk hE)

end Borcea.TenthFockCells

