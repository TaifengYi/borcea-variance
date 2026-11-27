import Borcea.EndpointTenthCellSound

namespace Borcea.TenthCells
open SmallMassGrid

/-- The cap on the ordinary-root term uses both the radius and the current
upper mass divided by the proposed degree threshold. -/
def scaledFee (N : ℚ) (b : Box) (p : Probe) : ℚ :=
  (245/10) * min (p.R^2) (b.u/N)

def ScaledGood (N : ℚ) (b : Box) (p : Probe) : Prop :=
  0≤b.l ∧ 0≤b.il ∧ 0<p.R ∧ p.R≤1/10 ∧ (p.R=1/10 ∨ b.u≤N*p.R^2) ∧
  0≤p.d ∧ 0≤p.c ∧ 0≤p.e ∧ 2*(1+p.R)*p.d≤1 ∧
  2*(p.c+p.R/(3*(1-p.R))) ≤ 1-p.R^2 ∧ p.e*(2*(1+p.R))^2≤2 ∧
  p.k≤256 ∧ argument b p<256 ∧ boundAtFee b p (scaledFee N b p)<1

instance (N : ℚ) (b : Box) (p : Probe) : Decidable (ScaledGood N b p) := by
  unfold ScaledGood; infer_instance

theorem ScaledGood.good {N : ℚ} (hN : 0<N) (hN1 : N≤100000)
    {b : Box} {p : Probe} (h : ScaledGood N b p) (hu : 0≤b.u) : Good b p := by
  obtain ⟨hl,hi,hR,hR1,hsize,hd,hc,he,hD,hC,hE,hk,harg,hbound⟩ := h
  refine ⟨hl,hi,hR,hR1,?_,hd,hc,he,hD,hC,hE,hk,harg,?_⟩
  · exact hsize.imp_right fun hh => hh.trans (mul_le_mul_of_nonneg_right hN1 (sq_nonneg _))
  · have hf : fee b p ≤ scaledFee N b p := mul_le_mul_of_nonneg_left
      (min_le_min_left _ (div_le_div_of_nonneg_left hu hN hN1)) (by norm_num)
    have hpos : 0≤posExp (argument b p) := by unfold posExp; positivity
    exact lt_of_le_of_lt
      (add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_right hf hpos) _) _) hbound

def Tree.checkAt (N : ℚ) : Tree → Box → Bool
  | .leaf p,b => decide (ScaledGood N b p)
  | .x t a c,b => a.checkAt N {b with u:=t} && c.checkAt N {b with l:=t}
  | .i t a c,b => a.checkAt N {b with iu:=t} && c.checkAt N {b with il:=t}

theorem Tree.locateAt {N : ℚ} {X I : ℝ} (tr : Tree) (b : Box) (hb : b.Contains X I)
    (hc : tr.checkAt N b = true) :
    ∃ (b' : Box) (p : Probe), b'.Contains X I ∧ ScaledGood N b' p := by
  induction tr generalizing b with
  | leaf p => exact ⟨b,p,hb,of_decide_eq_true hc⟩
  | x t a c ha hright =>
    obtain ⟨hlo,hup,hil,hiu⟩ := hb
    obtain ⟨ha',hc'⟩ := Bool.and_eq_true_iff.mp hc
    by_cases h : X≤(t:ℝ)
    · exact ha {b with u:=t} ⟨hlo,h,hil,hiu⟩ ha'
    · exact hright {b with l:=t} ⟨(le_of_not_ge h),hup,hil,hiu⟩ hc'
  | i t a c ha hright =>
    obtain ⟨hlo,hup,hil,hiu⟩ := hb
    obtain ⟨ha',hc'⟩ := Bool.and_eq_true_iff.mp hc
    by_cases h : I≤(t:ℝ)
    · exact ha {b with iu:=t} ⟨hlo,hup,hil,h⟩ ha'
    · exact hright {b with il:=t} ⟨hlo,hup,le_of_not_ge h,hiu⟩ hc'

end Borcea.TenthCells

