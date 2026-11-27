import Borcea.EndpointMediumRows
import Borcea.EndpointMediumShiftPrices

namespace Borcea.MediumShape
open BorceaVariance FiniteCells

private theorem degree_upper {m e : ℝ} (b : Box) (hm : b.degree.Contains m)
    (q : ℚ) (h : e≤q) (hm0 : 0≤m) : m*e≤(degreeUpper b q:ℝ) := by
  unfold degreeUpper;push_cast
  apply (mul_le_mul_of_nonneg_left h hm0).trans
  rcases le_total 0 (q:ℝ) with hq|hq
  · exact (mul_le_mul_of_nonneg_right hm.2 hq).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_right hm.1 hq).trans (le_max_left _ _)

theorem boundary_sound {m : ℕ} (hm : 0<m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {s ρ j : ℝ} (hs : s=secondMoment (reciprocalFamily a ζ))
    (hρ : (mean (reciprocalFamily a ζ)).re=ρ*a*s) (b : Box) (h : Coupon)
    (hb : b.Contains a s ρ m j) (hm0 : (0:ℝ)<b.degree.lo) (ha0 : (0:ℝ)≤b.radius.lo)
    (hp0 : (0:ℝ)≤b.ratio.hi) (hps : (b.ratio.hi:ℝ)*b.second.hi≤1)
    (hT : (0:ℝ)≤node h.panels h.top) (hT1 : (node h.panels h.top:ℝ)≤1)
    (valid : validBoundary b h=true) :
    let x := a*(1-(node h.panels h.top:ℝ))
    (m:ℝ)*‖(rootPoly z).eval (x:ℂ)‖/‖(rootPoly z).derivative.eval (z i)‖ ≤ (boundary b h:ℝ) := by
  intro x
  let X := shiftX b h
  let S : ℝ := b.second.hi
  let G := h.determinant
  have mp : 0<(m:ℝ) := by exact_mod_cast hm
  have ss : 0≤s := by rw [hs];exact QuadraticTangZhang.secondMoment_nonneg _
  have sp : 0≤S := ss.trans hb.second.2
  have ha := v.radius_pos.le
  have hx : 0≤x := mul_nonneg ha (sub_nonneg.mpr hT1)
  have hX : x≤(X:ℝ) := by
    dsimp only [X,shiftX,x];push_cast;exact mul_le_mul_of_nonneg_right hb.radius.2 (sub_nonneg.mpr hT1)
  have hx2 := pow_le_pow_left₀ hx hX 2
  obtain ⟨ordinary,gaussian,radial⟩ := shift_prices hm v ζ hζ hx
  rw [←hs] at ordinary gaussian radial
  have boundExp {e : ℝ} {p : ℚ} (h₁ : e≤p) (h₂ : p<32) : Real.exp e≤(FockArithmetic.expUp p:ℝ) :=
    (Real.exp_le_exp.mpr h₁).trans (FockArithmetic.expUp_sound p (by linarith only [h₂]))
  unfold validBoundary at valid
  unfold boundary
  dsimp only at valid ⊢
  split_ifs with zero neg
  · rw [if_pos zero] at valid
    have hh := of_decide_eq_true valid
    change ordinaryExponent b X<32 at hh
    have hprod := mul_le_mul (pow_le_pow_left₀ (by linarith only [hx] : 0≤1+x) (add_le_add_right hX 1) 2)
      hb.second.2 ss (sq_nonneg _)
    have hd := degree_upper b hb.degree ((((1+X)^2*b.second.hi-1)/2):ℚ)
      (e:=((1+x)^2*s-1)/2) (by push_cast;linarith only [hprod]) mp.le
    have he := boundExp (show (m:ℝ)*((1+x)^2*s-1)/2≤(ordinaryExponent b X:ℝ) by
      dsimp only [ordinaryExponent];linarith only [hd]) hh
    push_cast
    exact ordinary.trans (mul_le_mul (add_le_add_right hX 1) he (Real.exp_pos _).le (by linarith only [hx,hX] : 0≤1+(X:ℝ)))
  · rw [if_neg zero,if_pos neg] at valid
    obtain ⟨hxr,he⟩ := of_decide_eq_true valid
    have hxsmall : x≤6/25 := hX.trans (by simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,X] using (Rat.cast_le (K:=ℝ)).mpr hxr : (X:ℝ)≤6/25)
    apply (gaussian hxsmall).trans
    apply boundExp _ he
    have hd := degree_upper b hb.degree ((X^2/2+(b.second.hi-1)/2):ℚ) (e:=x^2/2+(s-1)/2)
      (by push_cast;linarith only [hx2,hb.second.2]) mp.le
    dsimp only [gaussianExponent];push_cast;linarith only [hx2,hd]
  · rw [if_neg zero,if_neg neg] at valid
    obtain ⟨hxr,hw,he₁,he₂⟩ := of_decide_eq_true valid
    have gp : (0:ℝ)<G := by exact_mod_cast (lt_of_le_of_ne (le_of_not_gt neg) (Ne.symm zero))
    let w : ℝ := deviation b G
    have wp : 0≤w := by dsimp only [w,G];exact_mod_cast hw
    have h₁ : ρ*s≤b.ratio.hi*b.second.hi := mul_le_mul hb.ratio.2 hb.second.2 ss hp0
    have h₂ : (b.radius.lo:ℝ)*(1-b.ratio.hi*b.second.hi)≤a*(1-ρ*s) :=
      mul_le_mul hb.radius.1 (sub_le_sub_left h₁ 1) (sub_nonneg.mpr hps) ha
    have gap : (G:ℝ)≤(m:ℝ)*(a-(mean (reciprocalFamily a ζ)).re-w) := by
      have eq : w=b.radius.lo*(1-(b.ratio.hi:ℝ)*b.second.hi)-(G:ℝ)/b.degree.lo := by simp [w,deviation]
      have g : (G:ℝ)/b.degree.lo≤a-ρ*a*s-w := by linarith only [h₂,eq]
      have H := mul_le_mul_of_nonneg_right hb.degree.1 (div_nonneg gp.le hm0.le)
      rw [mul_comm (b.degree.lo:ℝ),div_mul_cancel₀ _ hm0.ne'] at H
      rw [hρ];nlinarith only [H,mul_le_mul_of_nonneg_left g mp.le]
    apply (radial G w gp wp gap (hX.trans (by simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,X] using (Rat.cast_le (K:=ℝ)).mpr hxr : (X:ℝ)≤1/10))).trans
    push_cast;apply max_le_max
    · apply div_le_div_of_nonneg_right _ gp.le
      apply boundExp _ he₁
      push_cast
      nlinarith only [mul_le_mul (add_le_add_left hb.degree.2 1) hx2 (sq_nonneg x) (by linarith only [mp,hb.degree.2] : 0≤(b.degree.hi:ℝ)+1)]
    · let e := (13/25:ℚ)*X^2-(deviation b G)^2/8
      have he : 13/25*x^2-w^2/8≤(e:ℝ) := by dsimp only [e,w];push_cast;linarith only [hx2]
      have hd := degree_upper b hb.degree (e+(b.second.hi-1)/2)
        (e:=13/25*x^2-w^2/8+(s-1)/2) (by push_cast;linarith only [he,hb.second.2]) mp.le
      apply boundExp _ he₂
      change _≤((e+degreeUpper b (e+(b.second.hi-1)/2):ℚ):ℝ)
      push_cast;linarith only [hd,he]

end Borcea.MediumShape
