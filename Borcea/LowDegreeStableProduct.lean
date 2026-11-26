import Borcea.LowDegreeStableGeometry
import Borcea.LowDegreeReciprocalLoss

namespace Borcea.LowDegreeCover.ReciprocalLoss
open BorceaVariance FiniteExclusions

def expLower (k : ℕ) (x : ℚ) : ℚ := ∑ i∈Finset.range (k+1), x^i/(i.factorial:ℚ)

theorem expLower_sound {x : ℚ} (hx : 0≤x) (k : ℕ) : (expLower k x:ℝ)≤Real.exp (x:ℝ) := by
  simpa only [expLower,Rat.cast_sum,Rat.cast_div,Rat.cast_pow,Rat.cast_natCast] using
    Real.sum_le_exp_of_nonneg (show 0≤(x:ℝ) by exact_mod_cast hx) (k+1)

theorem loss_nonneg (m : ℕ) (b : Box) (V : ℚ) : 0≤loss m b V := by
  apply le_trans _ (le_max_right _ _)
  dsimp only [enhanced]
  split_ifs <;> positivity

theorem reciprocal_product_sound {m : ℕ} (hm : 0<m) (w : Configuration m) (b : Box) {V : ℚ}
    (hb : b.Contains w.a ‖mean w.q‖ (secondMoment w.q)) (hV : secondMoment w.critical≤(V:ℝ))
    (hal : 0≤b.al) (hsl : 0≤b.sl) (k : ℕ) :
    (∏ j, ‖w.q j‖^2)*(expLower k (loss m b V):ℝ) ≤ (b.sh:ℝ)^m := by
  have h := sound hm w b hb hV hal hsl
  have hne (j : Fin m) : (w.a:ℂ)-w.critical j≠0 := norm_pos_iff.mp (zero_lt_one.trans (w.far j))
  have hp (j) : 0<‖w.q j‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (reciprocal_ne_zero w.a w.critical hne j))
  have p0 := Finset.prod_pos (s:=Finset.univ) (fun j _ => hp j)
  have hs := (secondMoment_reciprocal_pos hm w.a w.critical hne).trans_le hb.2.2.2.2.2
  have logs : Real.log (∏ j, ‖w.q j‖^2) = -(2*∑j,Real.log ‖(w.a:ℂ)-w.critical j‖) := by
    rw [Real.log_prod (fun j _ => (hp j).ne')]
    simp only [Configuration.q,reciprocalFamily,norm_inv,Real.log_pow,Nat.cast_ofNat,
      Real.log_inv,mul_neg,Finset.sum_neg_distrib,← Finset.mul_sum]
  have sum : Real.log (∏ j, ‖w.q j‖^2)+(loss m b V:ℝ)≤(m:ℝ)*Real.log b.sh := by
    rw [logs]; linarith only [h]
  have exp := Real.exp_le_exp.mpr sum
  rw [Real.exp_add,Real.exp_log p0,Real.exp_nat_mul,Real.exp_log hs] at exp
  exact (mul_le_mul_of_nonneg_left (expLower_sound (loss_nonneg m b V) k) p0.le).trans exp

theorem stable_product_necessary {m : ℕ} (hm : 0<m) (w : Configuration m) (b : Box)
    {V Y γ : ℚ} (hb : b.Contains w.a ‖mean w.q‖ (secondMoment w.q)) (hV : secondMoment w.critical≤(V:ℝ))
    (hal : 0≤b.al) (hsl : 0≤b.sl) (hY : 0≤Y)
    (ordinary : (∏ j, ‖w.offset j‖^2)*(1+(γ:ℝ))≤(Y:ℝ)^m) (k : ℕ) :
    (((m:ℚ)+1)^2*(1+γ)*expLower k (loss m b V):ℝ)≤((Y*b.sh:ℚ):ℝ)^m := by
  have raw := reciprocal_product_sound hm w b hb hV hal hsl k
  have low : 0≤expLower k (loss m b V) := Finset.sum_nonneg (fun j _ =>
    div_nonneg (pow_nonneg (loss_nonneg m b V) _) (Nat.cast_nonneg _))
  have both := mul_le_mul ordinary raw
    (mul_nonneg (Finset.prod_nonneg (fun j _ => sq_nonneg _)) (by exact_mod_cast low))
    (pow_nonneg (by exact_mod_cast hY) m)
  have prod := (w.offset_product hm).2.2
  push_cast
  rw [mul_pow]
  apply le_trans _ both
  rw [← prod]
  exact le_of_eq (by ring)

def stableRejects (k m : ℕ) (b : Box) (V Y γ : ℚ) : Bool :=
  decide (0≤b.al ∧ 0≤b.sl ∧ 0≤Y ∧ (Y*b.sh)^m <
    ((m:ℚ)+1)^2*(1+γ)*expLower k (loss m b V))

theorem stable_product_incompatible {m : ℕ} (hm : 0<m) (w : Configuration m) (b : Box)
    {V Y γ : ℚ} (hb : b.Contains w.a ‖mean w.q‖ (secondMoment w.q)) (hV : secondMoment w.critical≤(V:ℝ))
    (ordinary : (∏ j, ‖w.offset j‖^2)*(1+(γ:ℝ))≤(Y:ℝ)^m) (k : ℕ) :
    stableRejects k m b V Y γ = false := by
  rw [stableRejects,decide_eq_false_iff_not]
  rintro ⟨hal,hsl,hY,hlt⟩
  have nec := stable_product_necessary hm w b hb hV hal hsl hY ordinary k
  exact (not_lt_of_ge nec) (by exact_mod_cast hlt)

end Borcea.LowDegreeCover.ReciprocalLoss
