import Borcea.CentroidWideLogSigned
import Borcea.CentroidWideOffsetData
import Borcea.SeventeenFineOffsets

namespace Borcea.FiniteExclusions.WideLog
open BorceaVariance

set_option maxRecDepth 30000

def offsetRow (i : Fin 512) : ℚ × ℚ := offsetData[i.val]'(by change i.val<512; exact i.isLt)

def validOffset (i : Fin 512) : Bool :=
  let u := offsetRow i
  let w := row i
  decide (0≤u.1 ∧ u.1^7≤(lower i)^11 ∧ w.c*upper i+w.L*(1-u.1)≤u.2)

set_option maxHeartbeats 0 in
theorem all_offsets : ∀i : Fin 512, validOffset i=true := by decide +kernel

private theorem total_mono : Monotone (fun i : Fin 512 => (row i).cap+(offsetRow i).2) := by
  rw [Fin.monotone_iff_le_succ]
  decide +kernel

private theorem cap_order : Monotone (fun i : Fin 512 => (row i).cap) := by
  rw [Fin.monotone_iff_le_succ]
  decide +kernel

private theorem offset_row_upper {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) (j : Fin n)
    (a : ℝ) (ha : 0 ≤ a) (hj : z j = (a:ℂ)) (c₀ : ℂ) (hc : ∑ k, z k = 0)
    (hcost : ∑ k, ‖z k-c₀‖^(17/10:ℝ) ≤ n) (hd : (rootPoly z).derivative.eval (z j) ≠ 0)
    (i : Fin 512) (hlo : (lower i:ℝ) ≤ a) (hhi : a ≤ (upper i:ℝ)) :
    Real.log ‖(rootPoly z).derivative.eval (z j)‖ ≤ (↑(n-1):ℝ)*(row i).cap+(offsetRow i).2 := by
  let w := row i
  have hv := all_valid i
  unfold valid at hv
  obtain ⟨hc0,hL,hdp,hdn,hhp,hhn,sp,sn,lp0,ln0,lpu,lnu,cp,cn,cm⟩ := of_decide_eq_true hv
  have pp : (0:ℝ) < w.dp := by exact_mod_cast hdp
  have pn : (0:ℝ) < w.dn := by exact_mod_cast hdn
  have pl : Real.log (w.dp:ℝ) ≤ w.lp := log_upper_witness (N:=64) (by decide) pp
    (by exact_mod_cast lp0) (by exact_mod_cast lpu)
  have nl : Real.log (w.dn:ℝ) ≤ w.ln := log_upper_witness (N:=64) (by decide) pn
    (by exact_mod_cast ln0) (by exact_mod_cast lnu)
  have h1 := (Rat.cast_le (K:=ℝ)).2 cp
  have h2 := (Rat.cast_le (K:=ℝ)).2 cn
  have h3 := (Rat.cast_le (K:=ℝ)).2 cm
  have hsp := (Rat.cast_le (K:=ℝ)).2 sp
  have hsn := (Rat.cast_le (K:=ℝ)).2 sn
  push_cast at h1 h2 h3 hsp hsn
  have hL' : (0:ℝ) ≤ w.L := by exact_mod_cast hL
  have bound := SharpLog.sharp_log_upper hn z j a ha hj c₀ hc hcost hd hL'
    (SharpLog.sharp_log_dual (c:=(w.c:ℝ)) (C:=(w.cap:ℝ)-w.L) (hp:=(w.hp:ℝ)) (hn:=(w.hn:ℝ)) hlo hhi hL' pp pn
      (by exact_mod_cast hhp) (by exact_mod_cast hhn) hsp hsn
      pl nl (by linarith only [h1]) (by linarith only [h2]))
  have hc' := mul_le_mul_of_nonneg_left hhi (by exact_mod_cast hc0 : 0 ≤ (w.c:ℝ))
  have hm : (↑(n-1):ℝ)=(n:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
  rw [hm] at bound ⊢
  obtain ⟨floN,fpow,off⟩ := of_decide_eq_true (all_offsets i)
  have hp0 : 0≤((offsetRow i).1:ℝ) := by exact_mod_cast floN
  have power : ((offsetRow i).1:ℝ) ≤ a^(11/7:ℝ) := by
    apply (pow_le_pow_iff_left₀ hp0 (Real.rpow_nonneg ha _) (by decide : (7:ℕ)≠0)).mp
    rw [← Real.rpow_mul_natCast ha,show (11/7:ℝ)*(7:ℕ)=11 by norm_num,show (11:ℝ)=(11:ℕ) by norm_num,Real.rpow_natCast]
    have low0 : 0≤(lower i:ℝ) := by unfold lower; positivity
    exact (show ((offsetRow i).1:ℝ)^7≤(lower i:ℝ)^11 by exact_mod_cast fpow).trans
      (pow_le_pow_left₀ low0 hlo _)
  have obs := (Rat.cast_le (K:=ℝ)).mpr off
  push_cast at obs
  change (w.c:ℝ)*(upper i:ℝ)+w.L*(1-(offsetRow i).1) ≤ (offsetRow i).2 at obs
  linarith only [bound,obs,hc',mul_le_mul_of_nonneg_left power hL']


def markedWide : SignedCover.Register :=
  ⟨fun x => upper (index x),fun x => (row (index x)).cap,fun x => (offsetRow (index x)).2⟩

theorem markedWide_supports : SharpLog.Weighted.Supports markedWide := by
  intro n hn z i a ha hi c hz cost hd x hax hx
  let j := index x
  obtain ⟨k,le,low,high⟩ := grid_cover j ha (hax.trans (Rat.cast_le.mpr hx))
  refine ⟨cap_nonneg _,?_⟩
  have rowb := offset_row_upper hn z i a ha hi c hz cost hd k low high
  have mono := (Rat.cast_le (K:=ℝ)).mpr (total_mono le)
  push_cast at mono
  have cc := (Rat.cast_le (K:=ℝ)).mpr (cap_order le)
  have count : 1 ≤ (↑(n-1):ℝ) := by exact_mod_cast (show 1≤n-1 by omega)
  change _≤(↑(n-1):ℝ)*(row j).cap+(offsetRow j).2
  nlinarith only [rowb,mono,mul_le_mul_of_nonneg_left cc (sub_nonneg.mpr count)]

/-- Mark-dependent ordinary support offsets on both marked-radius meshes. -/
def markedRegister : SignedCover.Register where
  upper x := if x≤1/2 then SharpLog.markedRegister.upper x else markedWide.upper x
  cap x := if x≤1/2 then SharpLog.markedRegister.cap x else markedWide.cap x
  offset x := if x≤1/2 then SharpLog.markedRegister.offset x else markedWide.offset x

theorem marked_supports : SharpLog.Weighted.Supports markedRegister := by
  intro n hn z i a ha hi c hz cost hd x hax hx
  by_cases h : x≤1/2
  · simp only [markedRegister,if_pos h] at hx ⊢
    exact SharpLog.marked_supports hn z i a ha hi c hz cost hd x hax hx
  · simp only [markedRegister,if_neg h] at hx ⊢
    exact markedWide_supports hn z i a ha hi c hz cost hd x hax hx

end Borcea.FiniteExclusions.WideLog
