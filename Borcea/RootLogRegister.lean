import Borcea.RootLogDual
import Borcea.RootLogData
import Mathlib.Order.Fin.Basic

namespace Borcea.FiniteExclusions.RootLog

def row (i : Fin 128) : Witness := witnesses[i.val]'(by
  change i.val < 128
  exact i.isLt)

def lower (i : Fin 128) : ℚ := (i.val:ℚ)/256
def upper (i : Fin 128) : ℚ := ((i.val:ℚ)+1)/256

def valid (i : Fin 128) : Bool :=
  let w := row i
  decide (0 ≤ w.c ∧ 0 ≤ w.L ∧ 0 < w.dp ∧ 0 < w.dn ∧ 0 < w.hp ∧ 0 < w.hn ∧
    |w.c-1/w.dp| ≤ w.L*(19/13)*w.hp^6 ∧ |w.c+1/w.dn| ≤ w.L*(19/13)*w.hn^6 ∧
    0 < 1+w.lp/32 ∧ 0 < 1+w.ln/32 ∧ w.dp ≤ (1+w.lp/32)^32 ∧ w.dn ≤ (1+w.ln/32)^32 ∧
    w.lp-1+upper i/w.dp+(6/13)*w.L*w.hp^19+w.L ≤ w.cap ∧
    w.ln-1-lower i/w.dn+(6/13)*w.L*w.hn^19+w.L ≤ w.cap ∧
    w.c*upper i+w.L ≤ 3/4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem all_valid : ∀ i : Fin 128, valid i = true := by decide +kernel

private theorem cap_mono : Monotone (fun i : Fin 128 => (row i).cap) := by
  rw [Fin.monotone_iff_le_succ]
  decide +kernel

theorem grid_cover (j : Fin 128) {a : ℝ} (ha : 0 ≤ a) (hj : a ≤ (upper j:ℝ)) :
    ∃ i : Fin 128, i ≤ j ∧ (lower i:ℝ) ≤ a ∧ a ≤ (upper i:ℝ) := by
  let k := ⌊256*a⌋₊
  let i : Fin 128 := ⟨min k j.val,lt_of_le_of_lt (min_le_right _ _) j.isLt⟩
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
    (hcost : ∑ k, ‖z k-c₀‖^(33/20:ℝ) ≤ n) (hd : (rootPoly z).derivative.eval (z j) ≠ 0)
    (i : Fin 128) (hlo : (lower i:ℝ) ≤ a) (hhi : a ≤ (upper i:ℝ)) :
    Real.log ‖(rootPoly z).derivative.eval (z j)‖ ≤ (↑(n-1):ℝ)*(row i).cap+3/4 := by
  let w := row i
  have hv := all_valid i
  unfold valid at hv
  obtain ⟨hc0,hL,hdp,hdn,hhp,hhn,sp,sn,lp0,ln0,lpu,lnu,cp,cn,cm⟩ := of_decide_eq_true hv
  have pp : (0:ℝ) < w.dp := by exact_mod_cast hdp
  have pn : (0:ℝ) < w.dn := by exact_mod_cast hdn
  have pl : Real.log (w.dp:ℝ) ≤ w.lp := log_upper_witness (N:=32) (by decide) pp
    (by exact_mod_cast lp0) (by exact_mod_cast lpu)
  have nl : Real.log (w.dn:ℝ) ≤ w.ln := log_upper_witness (N:=32) (by decide) pn
    (by exact_mod_cast ln0) (by exact_mod_cast lnu)
  have h1 := (Rat.cast_le (K:=ℝ)).2 cp
  have h2 := (Rat.cast_le (K:=ℝ)).2 cn
  have h3 := (Rat.cast_le (K:=ℝ)).2 cm
  have hsp := (Rat.cast_le (K:=ℝ)).2 sp
  have hsn := (Rat.cast_le (K:=ℝ)).2 sn
  push_cast at h1 h2 h3 hsp hsn
  have hL' : (0:ℝ) ≤ w.L := by exact_mod_cast hL
  have bound := physical_log_upper hn z j a ha hj c₀ hc hcost hd hL'
    (root_log_dual (c:=(w.c:ℝ)) (C:=(w.cap:ℝ)-w.L) (hp:=(w.hp:ℝ)) (hn:=(w.hn:ℝ)) hlo hhi hL' pp pn
      (by exact_mod_cast hhp) (by exact_mod_cast hhn) hsp hsn
      pl nl (by linarith only [h1]) (by linarith only [h2]))
  have hc' := mul_le_mul_of_nonneg_left hhi (by exact_mod_cast hc0 : 0 ≤ (w.c:ℝ))
  have hm : (↑(n-1):ℝ)=(n:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
  rw [hm] at bound ⊢
  have p := mul_nonneg hL' (Real.rpow_nonneg ha (19/13:ℝ))
  linarith only [bound,h3,hc',p]

/-- The ordinary log dual supplies a direct bound on the marked derivative
on each entire prefix of the first half-unit of the register. -/
theorem physical_log_cap {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) (j : Fin n)
    (a : ℝ) (ha : 0 ≤ a) (hj : z j = (a:ℂ)) (c₀ : ℂ) (hc : ∑ k, z k = 0)
    (hcost : ∑ k, ‖z k-c₀‖^(33/20:ℝ) ≤ n) (hd : (rootPoly z).derivative.eval (z j) ≠ 0)
    (u : Fin 128) (hhi : a ≤ (upper u:ℝ)) :
    Real.log ‖(rootPoly z).derivative.eval (z j)‖ ≤ (↑(n-1):ℝ)*(row u).cap+3/4 := by
  obtain ⟨i,hi,hl,hh⟩ := grid_cover u ha hhi
  exact (physical_row_upper hn z j a ha hj c₀ hc hcost hd i hl hh).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (by exact_mod_cast cap_mono hi)
      (Nat.cast_nonneg (n-1) : (0:ℝ) ≤ (n-1:ℕ))) _)

theorem log_degree_148 : (499/100:ℝ) < Real.log 148 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.le_log_one_add_of_nonneg (by norm_num : 0 ≤ (5/32:ℝ))
  rw [show (148:ℝ) = 2^7*(1+5/32) by norm_num,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
  norm_num at h2 ⊢
  linarith

/-- Rational leaf interface shared by the inner degree-148 register and its
stronger-exponent restrictions. -/
theorem physical148 {z : Fin 148 → ℂ} (j : Fin 148) (a : ℝ) (ha : 0 ≤ a) (hj : z j = (a:ℂ))
    (c₀ : ℂ) (hc : ∑ k, z k = 0) (hcost : ∑ k, ‖z k-c₀‖^(33/20:ℝ) ≤ 148)
    (hf : ∀ w, (rootPoly z).derivative.eval w = 0 → 1 ≤ dist (z j) w)
    (ζ : Fin 147 → ℂ) (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots)
    (A S : ℚ) (hA : a ≤ (A:ℝ)) (hS : BorceaVariance.secondMoment (BorceaVariance.reciprocalFamily a ζ) ≤ (S:ℝ))
    (u : Fin 128) (hu : A ≤ upper u) :
    499/100 < (147:ℚ)*((row u).cap+(S-1)/2)+3/4 := by
  have hd : (rootPoly z).derivative.eval (z j) ≠ 0 := fun h => by
    have hh := hf (z j) h
    rw [dist_self] at hh
    linarith
  have hl := physical_log_lower (by decide : 2 ≤ 148) z j a hj hd ζ hζ
  have hh := physical_log_cap (by decide : 2 ≤ 148) z j a ha hj c₀ hc hcost hd u
    (hA.trans (by exact_mod_cast hu))
  dsimp only at hl
  norm_num only [Nat.reduceSub,Nat.cast_ofNat] at hh hl
  apply (Rat.cast_lt (K:=ℝ)).mp
  push_cast
  linarith only [hh,hl,log_degree_148,hS]

end Borcea.FiniteExclusions.RootLog
