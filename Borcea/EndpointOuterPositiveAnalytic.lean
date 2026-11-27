import Borcea.EndpointOuterPositiveData
import Borcea.EndpointOuterSignedTail
import Borcea.EndpointOuterWindowGrid
import Borcea.EndpointWideGaussianComplete

namespace Borcea
open Set MeasureTheory BorceaVariance
theorem EndpointViolation.finite_window_scalar_test_tail {τ : ℝ}
    (sector : ∀L c : ℂ,0≤L.re → (54/100:ℝ)≤c.re → ‖c‖≤1 →
      (85/100:ℝ)≤(1+‖L‖)*‖∫t : ℝ in Ioi 0,Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖)
    {m : ℕ} (hm0 : 0<m) {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {h l : ℝ} (hh : 0<h) (hl : h≤l) (hl1 : l<1) (hla : l≤a)
    (hJ : let q := reciprocalFamily a ζ
      (∑j,(q j).im^2)≤23/100*(∑j,‖q j‖^2))
    (hTail : ‖∫u : ℝ in l..a,∏j,(1-(u:ℂ)*reciprocalFamily a ζ j)‖≤τ)
    (hD : let q := reciprocalFamily a ζ
      let W := ∑j,‖q j‖^2
      let X := (∑j,q j).re
      0<(W*l^2+2*W*l-2*X)/(2*(1+l)^2)) :
    let q := reciprocalFamily a ζ
    let W := ∑j,‖q j‖^2
    let X := (∑j,q j).re
    let C := (∑j,q j^2).re
    let V := Real.sqrt W+‖∑j,q j‖
    let S (u : ℝ) := W*u^3/(3*(1-u))
    let G (u : ℝ) := Real.exp (-X*u-C*u^2/2+S u)
    85/100 ≤ V/((m:ℝ)+1)*(a*Real.exp (1-a)) + V*((∫u in 0..h, S u*G u)+
      (∫u in h..l,G u)+τ + Real.exp (-h*X-C*h^2/2)/(X+h*C)) := by
  let q := reciprocalFamily a ζ
  let W := ∑j, ‖q j‖^2
  let M := ∑j, q j
  let Q := ∑j, q j^2
  obtain ⟨_,hw,hM,_,hQr,hQn,_⟩ := v.gaussian_reciprocal_moments hm0 ζ hζ
  change (m:ℝ) ≤ (1+a)^2*W at hw
  change Q.re = W-2*(∑ j,(q j).im^2) at hQr
  change (∑ j,(q j).im^2) ≤ 23/100*W at hJ
  have hWp : 0<W := by
    by_contra! h
    exact (not_le_of_gt (show (0:ℝ)<m by exact_mod_cast hm0))
      (hw.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h))
  have hQ : 54/100*W≤Q.re := by linarith only [hWp,hQr,hJ]
  apply finite_window_scalar_of_integral_tail (85/100) τ hm0 v ζ hζ hh hl hl1 hla
    hJ _ hTail hD
  exact wide_sector_rescale M Q hWp hM hQ hQn (fun L c _ _ => sector L c)


end Borcea

namespace Borcea.OuterPositive
open Set MeasureTheory BorceaVariance OuterWindow

theorem excludes {b : Region} {t : Trial} (good : Good b t)
    {m : ℕ} (hm : 299≤m) {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : (b.a.lo:ℝ)≤a)
    (hstats : let q := reciprocalFamily a ζ
      let W := ∑j,‖q j‖^2
      let X := (∑j,q j).re
      let C := (∑j,q j^2).re
      let V := Real.sqrt W+‖∑j,q j‖
      (b.w.lo:ℝ)≤W ∧ W≤(b.w.hi:ℝ) ∧ (b.r.lo:ℝ)*W≤X ∧ X≤(b.r.hi:ℝ)*W ∧
        (curveFloor b:ℝ)*W≤C ∧ V≤((t.root+t.moment:ℚ):ℝ) ∧
        V/((m:ℝ)+1)*(a*Real.exp (1-a)) ≤ ((t.root+t.moment)/(massLo b+1)*primitiveMax b:ℚ) ∧
        (∑ j,(q j).im^2)≤23/100*W) : False := by
  let q := reciprocalFamily a ζ
  let W := ∑j,‖q j‖^2
  let X := (∑ j,q j).re
  let Q := ∑j,q j^2
  let C := Q.re
  let V := Real.sqrt W+‖∑j,q j‖
  let c := window b t
  have hm0 : 0<m := by omega
  obtain ⟨blo,bhi,brl,bru,bc,bv,bp,bj⟩ := hstats
  change (c.lo:ℝ)≤W at blo
  change W≤(c.hi:ℝ) at bhi
  change (c.rl:ℝ)*W≤X at brl
  change X≤(c.ru:ℝ)*W at bru
  change (c.c:ℝ)*W≤C at bc
  change V≤(c.v:ℝ) at bv
  change (∑j,(q j).im^2)≤23/100*W at bj
  obtain ⟨b0,r0,j0,a2,ro,rp,mo,mp,hqtr,h1,bcurve,rd,sl,gd,cost'⟩ := good
  have c0 : 0≤c.c := by change 0≤max _ _;exact le_trans (by norm_num : (0:ℚ)≤54/100) (le_max_left _ _)
  have h0 : 0<c.h := by change 0<t.h;linarith only [hqtr]
  have v0 : 0≤c.v := add_nonneg ro mo
  let h : ℝ := c.h
  have hh : 0<h := by change 0<(c.h:ℝ);exact_mod_cast h0
  have hh1 : h<1 := by change (t.h:ℝ)<1;exact_mod_cast h1
  have hw : 0<(c.lo:ℝ) := by exact_mod_cast b0
  have hW := hw.trans_le blo
  have hV : 0≤V := by dsimp only [V]; positivity
  have rcast : 0≤(c.rl:ℝ) := by exact_mod_cast r0
  have ccast : 0≤(c.c:ℝ) := by exact_mod_cast c0
  have bvc : 0≤(c.v:ℝ) := by exact_mod_cast v0
  let k : ℝ := gain b
  have kg : 0≤k := by change 0≤(gain b:ℝ);unfold gain;split_ifs <;> norm_num
  have hX : 0≤X := (mul_nonneg rcast hW.le).trans brl
  have ha2 : 2≤a := (show (2:ℝ)≤(b.a.lo:ℝ) by exact_mod_cast a2).trans ha
  have cast_rad : (signedRad b t:ℝ)=(h^2-2*(c.ru:ℝ)*h)/(2*(1+h))+k*(c.rl:ℝ)*(1-h/3) := by simp [signedRad,rad,c,h,k,window]
  have cast_slope : (signedSlope b t:ℝ)=(h^2+2*h-2*(c.ru:ℝ))/(2*(1+h)^2)-k*(c.ru:ℝ)/3 := by simp [signedSlope,OuterWindow.slope,c,h,k,window]
  have cast_far : (far c:ℝ)=(c.rl:ℝ)*h+(c.c:ℝ)*h^2/2 := by simp [far,h]
  have cast_gd : (gaussDen c:ℝ)=(c.rl:ℝ)+h*(c.c:ℝ) := by simp [gaussDen,h]
  have rd' : 0≤(signedRad b t:ℝ) := by exact_mod_cast rd
  have sl' : 0<(signedSlope b t:ℝ) := by exact_mod_cast sl
  have gd' : 0<(gaussDen c:ℝ) := by exact_mod_cast gd
  have fr' : 0≤(far c:ℝ) := by rw [cast_far]; positivity
  have hrad : (c.lo:ℝ)*(signedRad b t:ℝ) ≤ (W*h^2-2*X*h)/(2*(1+h))+k*X*(1-h/3) := by
    apply (mul_le_mul_of_nonneg_right blo rd').trans
    rw [cast_rad,mul_add,←mul_div_assoc]
    apply add_le_add
    · rw [div_le_div_iff_of_pos_right (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right bru hh.le]
    · nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left brl kg)
        (show 0≤1-h/3 by linarith only [hh1])]
  have hsl : (c.lo:ℝ)*(signedSlope b t:ℝ) ≤ (W*h^2+2*W*h-2*X)/(2*(1+h)^2)-k*X/3 := by
    apply (mul_le_mul_of_nonneg_right blo sl'.le).trans
    rw [cast_slope,mul_sub,←mul_div_assoc]
    apply sub_le_sub
    · rw [div_le_div_iff_of_pos_right (by positivity)];nlinarith only [bru]
    · nlinarith only [mul_le_mul_of_nonneg_left bru kg]
  have hfar : (c.lo:ℝ)*(far c:ℝ)≤h*X+C*h^2/2 := by
    apply (mul_le_mul_of_nonneg_right blo fr').trans
    rw [cast_far]
    nlinarith only [mul_le_mul_of_nonneg_left brl hh.le,mul_le_mul_of_nonneg_right bc (sq_nonneg h)]
  have hgd : (c.lo:ℝ)*(gaussDen c:ℝ) ≤ X+h*C := by
    apply (mul_le_mul_of_nonneg_right blo gd'.le).trans
    rw [cast_gd]
    nlinarith only [brl,mul_le_mul_of_nonneg_left bc hh.le]
  have exp_bound (x : ℚ) (hx : 0≤(x:ℝ)) {y : ℝ} (hy : (x:ℝ)≤y) : Real.exp (-y)≤(SmallMassGrid.negExp x:ℝ) :=
    (Real.exp_le_exp.mpr (neg_le_neg hy)).trans (SmallMassGrid.negExp_sound _ (by exact_mod_cast hx))
  have E₁ := exp_bound (c.lo*signedRad b t) (by push_cast; positivity) (by simpa using hrad)
  have E₂ := exp_bound (c.lo*far c) (by push_cast; positivity) (by simpa using hfar)
  have tail₁ := div_le_div₀ ((Real.exp_pos _).le.trans E₁) E₁ (mul_pos hw sl') hsl
  have tail₂ := div_le_div₀ ((Real.exp_pos _).le.trans E₂) E₂ (mul_pos hw gd') hgd
  have integral := integral_bound_of_shape c b0 r0 c0 h0 h1 bcurve blo bhi brl bc
  have hqn (j : Fin m) : ‖q j‖≤1 := by
    have hj : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    have hh := v.outside _ (Polynomial.isRoot_of_mem_roots hj)
    change ‖((a:ℂ)-ζ j)⁻¹‖≤1
    rw [norm_inv];exact inv_le_one_of_one_le₀ (by simpa only [v.mark_eq,dist_eq_norm] using hh.le)
  let D := (W*h^2+2*W*h-2*X)/(2*(1+h)^2)
  let Φ := (W*h^2-2*X*h)/(2*(1+h))
  have hD : 0<D := by dsimp only [D];linarith only [(mul_pos hw sl').trans_le hsl,mul_nonneg kg hX]
  have tail : ‖∫u : ℝ in h..a,∏j,(1-(u:ℂ)*q j)‖≤Real.exp (-(Φ+k*X*(1-h/3)))/(D-k*X/3) := by
    by_cases hs : 3≤b.a.lo
    · have fa : 3≤a := (show (3:ℝ)≤(b.a.lo:ℝ) by exact_mod_cast hs).trans ha
      have hk : k=1/8 := by norm_num [k,gain,hs]
      have hJ := (v.gaussian_reciprocal_moments hm0 ζ hζ).2.2.2.1
      change a*(∑j,(q j).im^2)≤2*(1+a)*X at hJ
      have jj : (∑j,(q j).im^2)≤8/3*X := (mul_le_mul_iff_right₀ v.radius_pos).mp
        (by nlinarith only [hJ,mul_le_mul_of_nonneg_right fa hX])
      rw [hk];dsimp only [D,Φ];simp only [one_div_mul_eq_div,div_div]
      apply (reciprocal_segment_tail_signed q hqn (by change (1:ℝ)/4≤(t.h:ℝ);simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hqtr) (by linarith only [hh1,fa]) fa rfl
        (Complex.re_sum _ _) hX jj (v.segment_factor_budget hm0 ζ hζ v.radius_pos.le le_rfl) _).trans_eq
      · congr 2 <;> ring
      · rw [hk] at hsl
        change 0<D-X/24
        dsimp only [D];linarith only [(mul_pos hw sl').trans_le hsl]
    · have hk : k=0 := by simp [k,gain,hs]
      rw [hk];simp only [zero_mul,zero_div,add_zero,sub_zero]
      exact reciprocal_segment_tail q hqn hh (by linarith only [hh1,ha2]) rfl (Complex.re_sum _ _) hX
        (fun u hu hua=>v.segment_factor_budget hm0 ζ hζ (hh.le.trans hu) hua) hD
  have hphys := v.finite_window_scalar_test_tail endpoint_wide_gaussian_sector hm0 ζ hζ hh le_rfl hh1
    (by linarith only [hh1,ha2]) bj tail hD
  change 85/100≤V/((m:ℝ)+1)*(a*Real.exp (1-a))+V*(_+_+_+_) at hphys
  rw [intervalIntegral.integral_same,add_zero] at hphys
  have sum0 : 0≤((∑ l ∈ Finset.range count,step c l : ℚ):ℝ) := by
    apply le_trans _ integral;apply intervalIntegral.integral_nonneg hh.le
    intro u hu;positivity [show 0<1-u by linarith only [hu.2,hh1],hu.1]
  have z₁ : 0≤(SmallMassGrid.negExp (c.lo*signedRad b t):ℝ) := (Real.exp_pos _).le.trans
      (exp_bound _ (by push_cast; positivity) (by simpa using hrad))
  have z₂ : 0≤(SmallMassGrid.negExp (c.lo*far c):ℝ) := (Real.exp_pos _).le.trans
      (exp_bound _ (by push_cast; positivity) (by simpa using hfar))
  have ttotal := add_le_add (add_le_add integral tail₁) tail₂
  have nn := add_nonneg (add_nonneg sum0 (div_nonneg z₁ (mul_pos hw sl').le)) (div_nonneg z₂ (mul_pos hw gd').le)
  have htot := add_le_add bp ((mul_le_mul_of_nonneg_left ttotal hV).trans (mul_le_mul_of_nonneg_right bv nn))
  have hcost : (cost b t:ℝ)<((85/100:ℚ):ℝ) := Rat.cast_lt.mpr cost'
  dsimp only [cost] at hcost
  push_cast at hcost htot
  rw [show -(h*X+C*h^2/2) = -h*X-C*h^2/2 by ring] at htot
  change _≤V/((m:ℝ)+1)*(a*Real.exp (1-a))+V*(_+Real.exp (-(Φ+k*X*(1-h/3)))/(D-k*X/3)+_) at hphys
  apply (not_lt_of_ge (hphys.trans htot))
  simpa only [c,window,Rat.cast_add] using hcost

end Borcea.OuterPositive
