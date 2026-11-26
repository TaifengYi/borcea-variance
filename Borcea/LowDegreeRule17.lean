import Borcea.LowDegreeStableProduct
import Borcea.LowDegreeGammaPhysical

namespace Borcea.LowDegreeCover
open BorceaVariance FiniteExclusions FiniteCells

/-- Rule 17 combines the ordinary displacement product and the critical reciprocal product.
The three rational hypotheses on the Hermite parameter are checked at each box. -/
def rule17 (m k : ℕ) (b : Cell) (U V : ℚ) : Bool :=
  let n : ℚ := m+1
  let Y := n/m*(U+b.a.hi^2)
  let C := n/m^2*((m:ℚ)*U-b.a.lo^2)
  let s := min 1 ((6/n)^2/Y)-1
  let g := max 0 (max (b.a.lo-(U+b.a.hi^2)*b.r.hi/2) ((1+b.a.lo^2)*b.r.lo/2-b.a.hi))
  let γ := (m:ℚ)*(1/2+s/6+s^2/24+s^3/120)*((n/m*g)^2/C)
  decide (0≤b.a.lo ∧ 0≤b.r.lo ∧ 0<C ∧ -1≤s ∧ (1+s)*Y≤(6/n)^2) &&
    ReciprocalLoss.stableRejects k m b.box V Y γ

theorem rule17_sound {m : ℕ} (hn : 7≤m+1) (w : Configuration m) (hz : ∑j,w.z j=0)
    (b : Cell) (hw : w.inCell b) {U V : ℚ} (low : 1≤w.energy) (upper : w.energy≤(U:ℝ))
    (critical : secondMoment w.critical≤(V:ℝ)) (k : ℕ) : rule17 m k b U V=false := by
  let n : ℚ := m+1
  let Y := n/m*(U+b.a.hi^2)
  let C := n/m^2*((m:ℚ)*U-b.a.lo^2)
  let s := min 1 ((6/n)^2/Y)-1
  let g := max 0 (max (b.a.lo-(U+b.a.hi^2)*b.r.hi/2) ((1+b.a.lo^2)*b.r.lo/2-b.a.hi))
  let γ := (m:ℚ)*(1/2+s/6+s^2/24+s^3/120)*((n/m*g)^2/C)
  apply Bool.eq_false_iff.mpr
  intro ok
  change (decide (0≤b.a.lo ∧ 0≤b.r.lo ∧ 0<C ∧ -1≤s ∧ (1+s)*Y≤(6/n)^2) &&
    ReciprocalLoss.stableRejects k m b.box V Y γ)=true at ok
  obtain ⟨guard, pass⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨al,rl,cp,hs,side⟩ := of_decide_eq_true guard
  have hY : ((m:ℝ)+1)/m*((U:ℝ)+(b.a.hi:ℝ)^2)=(Y:ℝ) := by simp [Y,n]
  have hC : (((m:ℝ)+1)/m^2)*((m:ℝ)*U-(b.a.lo:ℝ)^2)=(C:ℝ) := by simp [C,n]
  have hside := (Rat.cast_le (K:=ℝ)).mpr side
  simp only [n,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_add,Rat.cast_ofNat,
    Rat.cast_natCast,Rat.cast_one] at hside
  have hg := w.gamma_box hn hz b hw (Ulow:=1) zero_le_one low upper
    (by exact_mod_cast al) (by exact_mod_cast rl) hY.le hC.le (by exact_mod_cast cp)
    (by exact_mod_cast hs) hside (g:=(g:ℝ)) (by exact_mod_cast (le_max_left 0 _))
    (by simp [g])
  have ordinary : (∏j,‖w.offset j‖^2)*(1+(γ:ℝ))≤(Y:ℝ)^m := by
    simpa only [γ,n,hermiteCoeff,Rat.cast_mul,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_natCast,Rat.cast_pow,Rat.cast_one] using hg
  rw [ReciprocalLoss.stable_product_incompatible (by omega) w b.box (Cell.box_contains hw)
    critical ordinary k] at pass
  contradiction

end Borcea.LowDegreeCover
