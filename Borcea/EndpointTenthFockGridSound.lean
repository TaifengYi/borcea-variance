import Borcea.EndpointTenthFockGrid
import Borcea.EndpointTenthFockEnvelope
import Borcea.EndpointTenthFockGaussianPanel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Borcea.TenthFockCells
open FiniteCells Set MeasureTheory

private theorem exponent_lt {X T : Itv} {k : ℚ} (hX : X.hi≤200) (ht : 0≤T.lo)
    (ht1 : T.lo≤1) (hk : 0<k) (hk1 : k≤7/5) : probeExponent X T k<16384 := by
  have h := pow_le_pow_left₀ hk.le hk1 2
  have h' := pow_le_pow_left₀ (sub_nonneg.mpr ht1) (show 1-T.lo≤1 by linarith only [ht]) 2
  have hh := mul_le_mul hX (add_le_add h' h) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (by norm_num : (0:ℚ)≤200)
  dsimp only [probeExponent]
  nlinarith only [hh,hk1]

private theorem selected_bounds {c : Cert} (hp : c.probes.all (fun k=>decide (0<k ∧ k≤7/5))=true)
    (j : ℕ) : 0<selected c j ∧ selected c j≤7/5 := by
  cases h : c.probes[j-1]? with
  | none => norm_num [selected,h]
  | some k =>
    simp only [selected,h,Option.getD_some]
    exact of_decide_eq_true ((List.all_eq_true.mp hp) k (List.mem_of_getElem? h))

theorem exclude_of_valid {M j : ℝ} (w : TenthFockReplay M j) {X J : Itv} {c : Cert}
    (hm : X.Contains M) (hj : J.Contains j) (hc : Valid X J c) : False := by
  obtain ⟨hX0,hXhi,hJ0,hn,hcut,hend0,hend1,hprobes,hcost⟩ := hc
  let P (i : ℕ) := (node c i:ℝ)
  have hnode i : P i=(i:ℝ)/(c.n:ℝ) := by simp [P,node]
  have hnR : 0<(c.n:ℝ) := by exact_mod_cast hn
  have hnQ : 0<(c.n:ℚ) := by exact_mod_cast hn
  have h0q i : 0≤node c i := by dsimp only [node]; positivity
  have h1q i (hi : i≤c.n) : node c i≤1 := (div_le_one hnQ).mpr (by exact_mod_cast hi)
  have h0r i : 0≤P i := Rat.cast_nonneg.mpr (h0q i)
  have h1r i (hi : i≤c.n) : P i≤1 := by simpa only [P,Rat.cast_one] using (Rat.cast_le (K:=ℝ)).mpr (h1q i hi)
  have hmono i : P i≤P (i+1) := by
    simp only [hnode,Nat.cast_add,Nat.cast_one]
    exact div_le_div_of_nonneg_right (by linarith) hnR.le
  have hm0 := (Rat.cast_pos.mpr hX0).le.trans hm.1
  have henv i (hi : i<c.cut) {t : ℝ} (ht : t∈Icc (P i) (P (i+1))) :
      w.f t≤(envelope X J c i:ℝ) := by
    have ht' : (panel c i).Contains t := ht
    have hup := h1q (i+1) (by omega)
    dsimp only [envelope]
    split_ifs with hs
    · exact gaussian_panel w hm hj ht' hX0 hJ0 (h0q _) hup
    · obtain ⟨hk,hk'⟩ := selected_bounds hprobes (index c i)
      apply ordinary_panel w hm ht' hX0 (h0q _) hup hk hk'
      exact exponent_lt hXhi (h0q _) (h1q i (by omega)) hk hk'
  let F (t : ℝ) := M*(w.weight t*w.f t)
  have hF : Continuous F := continuous_const.mul (w.continuous_weight.mul w.continuous_f)
  have hstep i (hi : i<c.cut) : (∫t in P i..P (i+1), F t)≤(step X J c i:ℝ) := by
    let E := (envelope X J c i:ℝ)
    let K := (X.hi:ℝ)/(1-P (i+1)/10)*E
    have hy := h1r (i+1) (by omega)
    have hd : 0<1-P (i+1)/10 := by linarith only [hy]
    have hu := intervalIntegral.integral_mono_on (μ:=volume) (hmono i) (hF.intervalIntegrable _ _)
      ((show Continuous (fun t : ℝ=>t*K) by fun_prop).intervalIntegrable _ _) (fun t ht=>by
        have ht0 := (h0r i).trans ht.1
        have ht1 := ht.2.trans hy
        have hw : w.weight t≤t/(1-P (i+1)/10) := (w.weight_bound t ⟨ht0,ht1⟩).trans
          (div_le_div_of_nonneg_left ht0 hd (by linarith only [ht.2]))
        have he : w.f t≤E := henv i hi ht
        have wh := mul_le_mul hw he (w.nonneg_f t) (div_nonneg ht0 hd.le)
        have mh := mul_le_mul hm.2 wh (mul_nonneg (w.nonneg_weight t ⟨ht0,ht1⟩) (w.nonneg_f t))
          (hm0.trans hm.2)
        dsimp only [F,K]
        apply mh.trans_eq
        ring)
    rw [intervalIntegral.integral_mul_const,integral_id] at hu
    apply hu.trans
    have hround := (Rat.cast_le (K:=ℝ)).mpr (le_roundup (
      ((panel c i).hi^2-(panel c i).lo^2)/2*X.hi/(1-(panel c i).hi/10)*envelope X J c i))
    apply le_trans _ hround
    simp only [P,K,E,panel,Rat.cast_mul,Rat.cast_div,Rat.cast_sub,Rat.cast_pow,Rat.cast_ofNat,
      Rat.cast_one]
    ring_nf
    exact le_rfl
  have hs := intervalIntegral.sum_integral_adjacent_intervals (a:=P) (n:=c.cut)
    (fun i _=>hF.intervalIntegrable (P i) (P (i+1)) (μ:=volume))
  have hiI : (∫t in (0:ℝ)..P c.cut,F t)≤((∑i ∈ Finset.range c.cut,step X J c i:ℚ):ℝ) := by
    rw [show P 0=0 by simp [P,node]] at hs
    rw [←hs,Rat.cast_sum]
    exact Finset.sum_le_sum (fun i hi=>hstep i (Finset.mem_range.mp hi))
  let T := QuarticEndpoint.I.pt (node c c.cut)
  have hp : T.Contains (P c.cut) := QuarticEndpoint.I.pt_mem _
  have hend := signed_panel w hm hj hp hX0 (h0q _) (h1q _ hcut) hend0 hend1
    (exponent_lt hXhi (h0q _) (h1q _ hcut) hend0 hend1)
  have hround := (Rat.cast_le (K:=ℝ)).mpr (le_roundup (probe X (realDrift J) (imagDrift X J) T c.terminal))
  have hb := w.primitive (P c.cut) ⟨h0r _,h1r _ hcut⟩
  have hcost' : (cost X J c:ℝ)<1 := by exact_mod_cast hcost
  change ((roundup (probe X (realDrift J) (imagDrift X J) T c.terminal)+
    ∑i ∈ Finset.range c.cut,step X J c i:ℚ):ℝ)<1 at hcost'
  rw [Rat.cast_add] at hcost'
  dsimp only [F] at hiI
  rw [intervalIntegral.integral_const_mul] at hiI
  linarith only [hcost',hb,hend,hround,hiI]

theorem exclude_of_covered {X J : Itv} (cover : Covered X J) {M j : ℝ}
    (hm : X.Contains M) (hj : J.Contains j) (w : TenthFockReplay M j) : False := by
  obtain ⟨A,B,c,hA,hB,hc⟩ := cover M j hm hj
  exact exclude_of_valid w hA hB hc

end Borcea.TenthFockCells

