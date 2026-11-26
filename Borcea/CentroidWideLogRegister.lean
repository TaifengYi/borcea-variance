import Borcea.SeventeenFineLogDual
import Borcea.CentroidWideLogData
import Mathlib.Order.Fin.Basic

namespace Borcea.FiniteExclusions.WideLog

set_option maxRecDepth 24000

def row (i : Fin 512) : RootLog.Witness := witnesses[i.val]'(by
  change i.val < 512
  exact i.isLt)

def lower (i : Fin 512) : ℚ := (i.val:ℚ)/256
def upper (i : Fin 512) : ℚ := ((i.val:ℚ)+1)/256

def valid (i : Fin 512) : Bool :=
  let w := row i
  decide (0 ≤ w.c ∧ 0 ≤ w.L ∧ 0 < w.dp ∧ 0 < w.dn ∧ 0 < w.hp ∧ 0 < w.hn ∧
    |w.c-1/w.dp| ≤ w.L*(11/7)*w.hp^4 ∧ |w.c+1/w.dn| ≤ w.L*(11/7)*w.hn^4 ∧
    0 < 1+w.lp/64 ∧ 0 < 1+w.ln/64 ∧ w.dp ≤ (1+w.lp/64)^64 ∧ w.dn ≤ (1+w.ln/64)^64 ∧
    w.lp-1+upper i/w.dp+(4/7)*w.L*w.hp^11+w.L ≤ w.cap ∧
    w.ln-1-lower i/w.dn+(4/7)*w.L*w.hn^11+w.L ≤ w.cap ∧
    w.c*upper i+w.L ≤ 19/25)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem all_valid : ∀ i : Fin 512, valid i = true := by decide +kernel

private theorem cap_mono : Monotone (fun i : Fin 512 => (row i).cap) := by
  rw [Fin.monotone_iff_le_succ]
  decide +kernel

theorem grid_cover (j : Fin 512) {a : ℝ} (ha : 0 ≤ a) (hj : a ≤ (upper j:ℝ)) :
    ∃ i : Fin 512, i ≤ j ∧ (lower i:ℝ) ≤ a ∧ a ≤ (upper i:ℝ) := by
  let k := ⌊256*a⌋₊
  let i : Fin 512 := ⟨min k j.val,lt_of_le_of_lt (min_le_right _ _) j.isLt⟩
  refine ⟨i, (min_le_right _ _ : min k j.val ≤ j.val), ?_, ?_⟩
  · have h : (i.val:ℝ) ≤ (k:ℝ) := by exact_mod_cast (min_le_left k j.val)
    have hk := Nat.floor_le (show 0 ≤ 256*a by positivity)
    simp only [lower,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat]
    change (↑k:ℝ) ≤ 256*a at hk
    linarith
  · rcases le_total k j.val with h | h
    · have hi : i.val = k := min_eq_left h
      simp only [upper,Rat.cast_div,Rat.cast_add,Rat.cast_natCast,Rat.cast_one,Rat.cast_ofNat,hi]
      have hk : 256*a < (k:ℝ)+1 := Nat.lt_floor_add_one _
      linarith
    · have hi : i = j := Fin.ext (min_eq_right h)
      exact hi ▸ hj

private theorem physical_row_upper {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) (j : Fin n)
    (a : ℝ) (ha : 0 ≤ a) (hj : z j = (a:ℂ)) (c₀ : ℂ) (hc : ∑ k, z k = 0)
    (hcost : ∑ k, ‖z k-c₀‖^(17/10:ℝ) ≤ n) (hd : (rootPoly z).derivative.eval (z j) ≠ 0)
    (i : Fin 512) (hlo : (lower i:ℝ) ≤ a) (hhi : a ≤ (upper i:ℝ)) :
    Real.log ‖(rootPoly z).derivative.eval (z j)‖ ≤ (↑(n-1):ℝ)*(row i).cap+19/25 := by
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
  have p := mul_nonneg hL' (Real.rpow_nonneg ha (11/7:ℝ))
  linarith only [bound,h3,hc',p]

/-- The ordinary log dual supplies a direct bound on the marked derivative
on each entire prefix through radius two of the register. -/
theorem physical_log_cap {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) (j : Fin n)
    (a : ℝ) (ha : 0 ≤ a) (hj : z j = (a:ℂ)) (c₀ : ℂ) (hc : ∑ k, z k = 0)
    (hcost : ∑ k, ‖z k-c₀‖^(17/10:ℝ) ≤ n) (hd : (rootPoly z).derivative.eval (z j) ≠ 0)
    (u : Fin 512) (hhi : a ≤ (upper u:ℝ)) :
    Real.log ‖(rootPoly z).derivative.eval (z j)‖ ≤ (↑(n-1):ℝ)*(row u).cap+19/25 := by
  obtain ⟨i,hi,hl,hh⟩ := grid_cover u ha hhi
  exact (physical_row_upper hn z j a ha hj c₀ hc hcost hd i hl hh).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (by exact_mod_cast cap_mono hi)
      (Nat.cast_nonneg (n-1) : (0:ℝ) ≤ (n-1:ℕ))) _)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cap_nonneg : ∀ j : Fin 512, 0 ≤ (row j).cap := by decide +kernel

end Borcea.FiniteExclusions.WideLog
