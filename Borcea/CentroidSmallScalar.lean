import Borcea.RootLogRegister
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Borcea.CentroidSmall
open FiniteExclusions.RootLog

noncomputable def rate : ℝ := 51/50

noncomputable def score (C x : ℝ) := C/x - (C/x+C-1)*Real.exp (-rate*x)

/-- The continuous degree parameter is eliminated by monotonicity once x≥1. -/
theorem score_antitone {C : ℝ} (hC : 1 ≤ C) (hC' : C ≤ 3) :
    AntitoneOn (score C) (Set.Ici 1) := by
  have der (x : ℝ) (hx : 1≤x) :
      HasDerivAt (score C)
        (((C+rate*C*x+rate*(C-1)*x^2)*Real.exp (-rate*x)-C)/x^2) x := by
    have hx' : x ≠ 0 := by linarith
    have h₁ := (hasDerivAt_const x C).div (hasDerivAt_id x) hx'
    have h₂ := (((hasDerivAt_id x).const_mul (-rate)).exp)
    convert h₁.sub (((h₁.add_const C).sub_const 1).mul h₂) using 1 <;>
      first | rfl | (dsimp [score]; field_simp; ring)
  apply antitoneOn_of_deriv_nonpos (convex_Ici 1)
    (fun x hx => (der x hx).continuousAt.continuousWithinAt)
    (fun x hx => (der x (interior_subset hx)).differentiableAt.differentiableWithinAt)
  intro x hx
  have hx' : 1 ≤ x := interior_subset hx
  rw [(der x hx').deriv]
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  apply sub_nonpos.mpr
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  have h := Real.sum_le_exp_of_nonneg (by dsimp [rate]; positivity : 0 ≤ rate*x) 4
  norm_num [Finset.sum_range_succ] at h
  have hx3 := mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx')
  have he : 1+rate*x+(2/3)*rate*x^2 ≤ Real.exp (rate*x) := by
    dsimp [rate] at h ⊢; nlinarith only [h,hx3,sq_nonneg x]
  have hc3 : C-1 ≤ 2/3*C := by linarith
  nlinarith only [mul_le_mul_of_nonneg_left he (show 0≤C by linarith),
    mul_le_mul_of_nonneg_right hc3 (show 0≤rate*x^2 by dsimp [rate]; positivity)]

def idx (i : Fin 48) : Fin 128 := ⟨i,by omega⟩
def lo (i : Fin 48) := lower (idx i)
def hi (i : Fin 48) := upper (idx i)
def cap (i : Fin 48) := (row (idx i)).cap
def coef (i : Fin 48) := 2+4*hi i+19/6*(hi i)^2
def joint (i : Fin 48) := 3*hi i*(hi i+1/299)
def floorX (i : Fin 48) :=
  max ((47/20)/coef i) (max (299*(lo i)^2/coef i)
    ((99/20)*(lo i)^2/(cap i*(2+4*hi i))))

theorem exists_row {a : ℝ} (ha : 0≤a) (hb : a≤3/16) :
    ∃ i : Fin 48, (lo i:ℝ) ≤ a ∧ a ≤ (hi i:ℝ) := by
  obtain ⟨j,hj,hl,hh⟩ := grid_cover (47 : Fin 128) ha
    (by convert hb using 1; norm_num [upper])
  have hjv : j.val ≤ 47 := hj
  let i : Fin 48 := ⟨j,by omega⟩
  have hij : idx i=j := Fin.ext rfl
  exact ⟨i,by simpa only [lo,hij] using hl,by simpa only [hi,hij] using hh⟩

private def expUpper (y : ℚ) : ℚ :=
  let t := (51/200)*y
  (1+t+t^2/2+t^3/6+t^4/24+t^5/120+7*t^6/4320)^4

private def valid (i : Fin 48) : Bool :=
  let x := floorX i
  let C := coef i
  decide (0 < cap i ∧ cap i ≤ 1/2 ∧ 1 ≤ x ∧ (51/200)*x ≤ 1 ∧ 1 ≤ C ∧ C ≤ 3 ∧
    C/x-(C/x+C-1)/expUpper x+joint i < 1)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem valid_all : ∀ i : Fin 48, valid i = true := by decide +kernel

theorem row_facts (i : Fin 48) :
    (0:ℝ) < cap i ∧ (cap i:ℝ) ≤ 1/2 ∧ (1:ℝ) ≤ floorX i ∧
    (1:ℝ) ≤ coef i ∧ (coef i:ℝ) ≤ 3 ∧ score (coef i) (floorX i)+joint i < 1 := by
  have h := valid_all i
  dsimp [valid] at h
  obtain ⟨c₀,c₁,x₀,x₁,C₀,C₁,test⟩ := of_decide_eq_true h
  refine ⟨by exact_mod_cast c₀,by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr c₁,by exact_mod_cast x₀,
    by exact_mod_cast C₀,by exact_mod_cast C₁,?_⟩
  let x : ℝ := floorX i
  let C : ℝ := coef i
  let t : ℝ := (51/200)*x
  have hx : 1 ≤ x := by dsimp only [x]; exact_mod_cast x₀
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have ht' : t ≤ 1 := by simpa only [t,x,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,Rat.cast_mul]
                            using (Rat.cast_le (K:=ℝ)).mpr x₁
  have he := Real.exp_bound' ht ht' (by decide : 0<6)
  norm_num [Finset.sum_range_succ] at he
  have hE : Real.exp (rate*x) ≤ (expUpper (floorX i):ℝ) := by
    rw [show rate*x=(4:ℕ)*t by dsimp [t,rate]; push_cast; ring,Real.exp_nat_mul]
    have he' : Real.exp t ≤ 1+t+t^2/2+t^3/6+t^4/24+t^5/120+7*t^6/4320 := by linarith
    simpa [expUpper,t,x] using pow_le_pow_left₀ (Real.exp_nonneg _) he' 4
  have htst := (Rat.cast_lt (K:=ℝ)).mpr test
  push_cast at htst
  change score C x + _ < _
  apply lt_of_le_of_lt _ htst
  dsimp only [score]
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv]
  have hnum : 0 ≤ C/x+C-1 := by
    have hh : 1 ≤ C := by dsimp only [C]; exact_mod_cast C₀
    linarith [div_nonneg (by linarith : 0≤C) (by linarith : 0≤x)]
  linarith only [div_le_div_of_nonneg_left hnum (Real.exp_pos _) hE]

end Borcea.CentroidSmall
