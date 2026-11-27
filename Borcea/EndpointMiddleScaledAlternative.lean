import Borcea.EndpointMiddleScaledMesh

namespace Borcea.ScaledDrift
open BorceaVariance MeasureTheory Set

theorem chord_nonneg (b : Box) (l h : ℚ) : 0≤chordPanel b l h := by
  unfold chordPanel
  split_ifs
  · apply le_min (panel_nonneg ..)
    unfold priced
    split_ifs <;> first | exact le_min (by norm_num) (by unfold SmallMassGrid.negExp;positivity) | norm_num
  · exact panel_nonneg ..

theorem chord_sound {m : ℕ} (hm : 0<m) (q : Fin m→ℂ) (hq : ∀j, ‖q j‖≤1)
    (b : Box) {W X g a u : ℝ} (hW : ∑j,‖q j‖^2=W) (hR : ∑j,(q j).re=g*X)
    (hJ : (∑j,(q j).im^2)≤(b.imag:ℝ)*W) (hx : X^2=W)
    (hr : 0<(b.root:ℝ)) (hrX : (b.root:ℝ)≤X)
    (hg : (5/2)/(b.root:ℝ)≤(b.lo:ℝ)) (gl : (b.lo:ℝ)≤g) (gu : g≤(b.hi:ℝ))
    (l h : ℚ) (hl : 0≤(l:ℝ)) (hlx : (l:ℝ)≤u*X) (hux : u*X≤(h:ℝ))
    (hu : 0≤u) (hu6 : u≤6) (hf : (∑j,‖1-(u:ℂ)*q j‖)≤m)
    (ap : 0<a) (scale : 6*(g/X)≤a) (energy : g^2≤m) (he : factorMean q a 1≤1) :
    directMajorant q u 1≤W*(chordPanel b l h:ℝ) := by
  have xp := hr.trans_le hrX
  have wp : 0<W := hx ▸ sq_pos_of_pos xp
  have lp : 0<(b.lo:ℝ) := (by positivity : 0<(5/2)/(b.root:ℝ)).trans_le hg
  have p := panel_sound hm q hq b hW hR hJ hx hr hrX hg (mul_le_mul_of_nonneg_right gl xp.le)
    (mul_le_mul_of_nonneg_right gu xp.le) l h hl hlx hux hu hu6 hf
  unfold chordPanel
  split_ifs with h3
  · rw [Rat.cast_min,mul_min_of_nonneg _ _ wp.le]
    apply le_min p
    have cap : directMajorant q u 1≤W*3 := by
      apply p.trans (mul_le_mul_of_nonneg_left _ wp.le)
      have cp (f s : ℚ) : priced f s≤3 := by unfold priced;split_ifs <;> first | exact min_le_left .. | rfl
      have : panel b l h≤3 := by
        unfold panel;dsimp only
        apply (min_le_left _ _).trans
        split_ifs <;> first | apply cp | rfl
      exact_mod_cast this
    let s := min (b.lo*l/2) (3/10*b.lo^2)
    have m0 : (s:ℝ)≤min (g*(u*X)/2) (3/10*g^2) := by
      dsimp only [s]
      push_cast
      apply min_le_min
      · linarith only [mul_le_mul gl hlx hl (lp.le.trans gl)]
      · linarith only [pow_le_pow_left₀ lp.le gl 2]
    have e3 : (h:ℝ)≤3*b.lo := by exact_mod_cast h3
    have ch := chord_point hm q ap wp xp (lp.trans_le gl) hW hx hR scale energy he hu
      (by linarith only [hux,e3,gl])
    change _≤W*(priced 3 s:ℝ)
    unfold priced
    split_ifs with pos
    · rw [Rat.cast_min,Rat.cast_ofNat,Rat.cast_mul,Rat.cast_ofNat,mul_min_of_nonneg _ _ wp.le]
      exact le_min cap (ch.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((Real.exp_le_exp.mpr (neg_le_neg m0)).trans (SmallMassGrid.negExp_sound s pos)) (by norm_num)) wp.le))
    · simpa only [Rat.cast_ofNat] using cap
  · exact p

def panelDirect (b : Box) (j : ℕ) : ℚ := chordPanel b (node j) (node (j+1))

def panelCubic (b : Box) (j : ℕ) : ℚ := node (j+1)/b.root*panelDirect b j

def weight (b : Box) : ℚ := 1/b.lo+1+1/(1-2*b.imag)

def DirectOK (b : Box) : Prop := sumPrice (panelDirect b)+1/100<78/100

def AdjOK (A : ℚ) (b : Box) : Prop :=
  (b.imag≤23/100 ∨ A≤3/20) ∧ b.imag<1/2 ∧
    weight b*(31/1000+sumPrice (panelCubic b)+A/100)+9/5*A<85/100

instance (b : Box) : Decidable (DirectOK b) := by unfold DirectOK;infer_instance
instance (A : ℚ) (b : Box) : Decidable (AdjOK A b) := by unfold AdjOK;infer_instance

end Borcea.ScaledDrift

