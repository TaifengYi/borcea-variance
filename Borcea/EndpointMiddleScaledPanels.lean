import Borcea.EndpointMiddleScaledHalf

namespace Borcea.ScaledDrift
open BorceaVariance MeasureTheory Set

/-- A box for scaled real drift, with a lower bound for the square root of
the reciprocal energy and an upper bound for its imaginary fraction. -/
structure Box where
  lo : ℚ
  hi : ℚ
  root : ℚ
  imag : ℚ
  deriving Repr

def node (j : ℕ) : ℚ := j/8

def priced (factor score : ℚ) : ℚ :=
  if 0≤score then min 3 (factor*SmallMassGrid.negExp score) else 3

def panel (b : Box) (l h : ℚ) : ℚ :=
  let u := h/b.root
  let k := 1/2-b.imag-17/24*u
  let s := (b.lo-(5/2)/b.root)*l+min (k*l^2) (k*h^2)
  let g := l^2-2*b.hi*h
  min (if u≤3/5 then priced 1 s else 3)
    (if u≤1 then priced 4 (g/6) else priced 3 (g/14))

def price (b : Box) : ℚ :=
  ∑ j ∈ Finset.range 160, ((node (j+1))^2-(node j)^2)/2*panel b (node j) (node (j+1))

private theorem priced_nonneg {f s : ℚ} (hf : 0≤f) : 0≤priced f s := by
  unfold priced
  split_ifs
  · exact le_min (by norm_num) (mul_nonneg hf (by unfold SmallMassGrid.negExp; positivity))
  · norm_num

theorem panel_nonneg (b : Box) (l h : ℚ) : 0≤panel b l h := by
  unfold panel
  dsimp only
  apply le_min <;> split_ifs <;> first | apply priced_nonneg (by norm_num) | norm_num

private theorem priced_sound {W F : ℝ} (hw : 0≤W) (hcap : F≤W*3) (f s : ℚ)
    (hf : 0≤(f:ℝ)) (he : F≤W*((f:ℝ)*Real.exp (-(s:ℝ)))) : F≤W*(priced f s:ℝ) := by
  unfold priced
  split_ifs with h
  · rw [Rat.cast_min,Rat.cast_ofNat,Rat.cast_mul,mul_min_of_nonneg _ _ hw]
    exact le_min hcap (he.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (SmallMassGrid.negExp_sound s h) hf) hw))
  · simpa only [Rat.cast_ofNat] using hcap

theorem panel_sound {m : ℕ} (hm : 0<m) (q : Fin m→ℂ) (hq : ∀j, ‖q j‖≤1)
    (b : Box) {W R X u : ℝ} (hW : ∑j,‖q j‖^2=W) (hR : ∑j,(q j).re=R)
    (hJ : (∑j,(q j).im^2)≤(b.imag:ℝ)*W) (hx : X^2=W)
    (hr : 0<(b.root:ℝ)) (hrX : (b.root:ℝ)≤X)
    (hg : (5/2)/(b.root:ℝ)≤(b.lo:ℝ)) (hgl : (b.lo:ℝ)*X≤R) (hgu : R≤(b.hi:ℝ)*X)
    (l h : ℚ) (hl : 0≤(l:ℝ)) (hlx : (l:ℝ)≤u*X) (hux : u*X≤(h:ℝ))
    (hu : 0≤u) (hu6 : u≤6) (hf : (∑j,‖1-(u:ℂ)*q j‖)≤m) :
    directMajorant q u 1 ≤ W*(panel b l h:ℝ) := by
  let F := directMajorant q u 1
  have hw : 0≤W := hx ▸ sq_nonneg X
  have xx := hr.trans_le hrX
  have hh := hl.trans (hlx.trans hux)
  have ux : u≤(h:ℝ)/b.root := (le_div_iff₀ hr).mpr
    ((mul_le_mul_of_nonneg_left hrX hu).trans hux)
  have wr : W=(m:ℝ)*secondMoment q := hW.symm.trans (sum_sq_eq_card_mul_secondMoment hm q)
  have fmean : factorMean q u 1≤1 := by
    simpa only [factorMean,Complex.ofReal_one,mul_one,div_le_one (show 0<(m:ℝ) by exact_mod_cast hm)] using hf
  have cap : F≤W*3 := by
    have d := deleted_mean_exp hm q u 1
    rw [←wr] at d
    have e := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
      (Nat.cast_nonneg (α:=ℝ) m) (sub_nonpos.mpr fmean))
    exact d.trans (mul_le_mul_of_nonneg_left (by linarith only [e]) hw)
  let k : ℝ := 1/2-(b.imag:ℝ)-17/24*((h:ℝ)/b.root)
  have quad : min (k*(l:ℝ)^2) (k*(h:ℝ)^2) ≤ k*(u*X)^2 := by
    rcases le_total 0 k with hk|hk
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hlx 2) hk)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (mul_nonneg hu xx.le) hux 2) hk)
  have g0 : 0≤(b.lo:ℝ) := (by positivity : 0≤(5/2)/(b.root:ℝ)).trans hg
  have glhi : (b.lo:ℝ)≤(b.hi:ℝ) := (mul_le_mul_iff_left₀ xx).mp (hgl.trans hgu)
  have glin := mul_le_mul_of_nonneg_left hlx (sub_nonneg.mpr hg)
  have tmp : 5/2≤((5/2)/(b.root:ℝ))*X := by
    have d := mul_le_mul_of_nonneg_left hrX (by positivity : 0≤(5/2)/(b.root:ℝ))
    rwa [div_mul_cancel₀ _ hr.ne'] at d
  have hs : ((b.lo:ℝ)-(5/2)/b.root)*l+min (k*(l:ℝ)^2) (k*(h:ℝ)^2) ≤
      (R-5/2)*u+(1/2-(b.imag:ℝ)-17/24*u)*W*u^2 := by
    have hk : k≤1/2-(b.imag:ℝ)-17/24*u := by dsimp [k]; linarith only [ux]
    nlinarith only [glin,quad,mul_le_mul_of_nonneg_right hgl hu,
      mul_le_mul_of_nonneg_right tmp hu,mul_le_mul_of_nonneg_right hk (sq_nonneg (u*X)),
      congrArg (fun t:ℝ => (1/2-(b.imag:ℝ)-17/24*u)*u^2*t) hx]
  have sg : (l:ℝ)^2-2*(b.hi:ℝ)*h ≤ u^2*W-2*u*R := by
    nlinarith only [pow_le_pow_left₀ hl hlx 2,mul_le_mul_of_nonneg_right hgu hu,
      mul_le_mul_of_nonneg_left hux (g0.trans glhi),congrArg (fun t:ℝ=>u^2*t) hx]
  unfold panel
  dsimp only
  rw [Rat.cast_min,mul_min_of_nonneg _ _ hw]
  apply le_min
  · split_ifs with hsml
    · apply priced_sound hw cap _ _ (by norm_num)
      have H := half_signed q hq hu (ux.trans (by simpa only [Rat.cast_div,Rat.cast_ofNat] using ((Rat.cast_le (K:=ℝ)).mpr hsml))) hW hR hJ
      push_cast
      rw [one_mul]
      apply H.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hw)
      dsimp only [k] at hs
      linarith only [hs]
    · simpa only [Rat.cast_ofNat] using cap
  · split_ifs with hunit
    · apply priced_sound hw cap _ _ (by norm_num)
      have H := middle_deleted_decay_unit q hq hu (ux.trans (by exact_mod_cast hunit)) hf
      rw [hW,hR,mul_assoc] at H
      apply H.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)) hw)
      push_cast
      linarith only [sg]
    · apply priced_sound hw cap _ _ (by norm_num)
      have H := compact_deleted_decay q hq hu hu6 hf
      rw [hW,hR,mul_assoc] at H
      apply H.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)) hw)
      push_cast
      linarith only [sg]

end Borcea.ScaledDrift
