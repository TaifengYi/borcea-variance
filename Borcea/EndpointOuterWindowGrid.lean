import Borcea.EndpointOuterWindowData
import Borcea.EndpointSmallMassSound
import Borcea.EndpointFiniteGaussianTest
import Borcea.EndpointGaussianComplete

namespace Borcea.OuterWindow
open MeasureTheory Set BorceaVariance

private theorem curve_mono {t u : ℝ} (ht : 0≤t) (htu : t≤u) (hu : u<1) :
    t/(3*(1-t))≤u/(3*(1-u)) := by
  rw [div_le_div_iff₀ (by positivity [show 0<1-t by linarith]) (by positivity [show 0<1-u by linarith])]
  nlinarith only [htu]

theorem integral_bound_of_shape (b : Box) (bl : 0<b.lo) (br : 0≤b.rl) (bc : 0≤b.c) (bh : 0<b.h) (bhu : b.h<1) (bcurve : 0≤curve b b.h) {W X C : ℝ}
    (hWl : (b.lo:ℝ)≤W) (hWu : W≤(b.hi:ℝ))
    (hX : (b.rl:ℝ)*W≤X) (hC : (b.c:ℝ)*W≤C) :
    (∫u : ℝ in 0..(b.h:ℝ), W*u^3/(3*(1-u))*
      Real.exp (-X*u-C*u^2/2+W*u^3/(3*(1-u)))) ≤
        ((∑ j ∈ Finset.range count,step b j : ℚ):ℝ) := by

  have wl : 0<(b.lo:ℝ) := by exact_mod_cast bl
  have r0 : 0≤(b.rl:ℝ) := by exact_mod_cast br
  have hp : 0<(b.h:ℝ) := by exact_mod_cast bh
  have h1 : (b.h:ℝ)<1 := by exact_mod_cast bhu
  have W0 := wl.le.trans hWl
  let S (u : ℝ) := W*u^3/(3*(1-u))
  let g (u : ℝ) := S u*Real.exp (-X*u-C*u^2/2+S u)
  have hs : ContinuousOn S (Icc 0 (b.h:ℝ)) := by
    dsimp [S]; apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro u hu; positivity [show 0<1-u by linarith only [hu.2,h1]]
  have hg : ContinuousOn g (Icc 0 (b.h:ℝ)) := by dsimp [g]; fun_prop
  let a (j : ℕ) : ℝ := (node b j:ℝ)
  have av (j : ℕ) : a j=(b.h:ℝ)*j/128 := by simp [a,node,count]
  have aj {j : ℕ} (hj : j<count) : 0≤a j ∧ a j≤a (j+1) ∧ a (j+1)≤b.h := by
    have hj' : (j:ℝ)+1≤128 := by exact_mod_cast (show j+1≤128 from hj)
    simp only [av,Nat.cast_add,Nat.cast_one]
    refine ⟨by positivity,by nlinarith only [hp],?_⟩
    nlinarith only [mul_le_mul_of_nonneg_left hj' hp.le]
  have hi (j : ℕ) (hj : j<count) : IntervalIntegrable g volume (a j) (a (j+1)) := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le (aj hj).2.1]
    exact hg.mono (Icc_subset_Icc (aj hj).1 (aj hj).2.2)
  have sum := intervalIntegral.sum_integral_adjacent_intervals (a:=a) (n:=count)
    hi
  have a0 : a 0=0 := by simp [av]
  have aN : a count=(b.h:ℝ) := by norm_num [av,count]
  change (∫u in 0..(b.h:ℝ),g u) ≤ _
  rw [a0,aN] at sum
  rw [←sum,Rat.cast_sum]
  apply Finset.sum_le_sum
  intro j hj'
  have hj := Finset.mem_range.mp hj'
  obtain ⟨al,ad,au⟩ := aj hj
  let U := a (j+1)
  let L := a j
  let E := (SmallMassGrid.negExp (score b j):ℝ)
  have u1 : U<1 := au.trans_lt h1
  have u0 : 0≤U := al.trans ad
  have cv : 0 ≤ (b.c:ℝ)/2-U/(3*(1-U)) := by
    have bh' : 0 ≤ (b.c:ℝ)/2-(b.h:ℝ)/(3*(1-(b.h:ℝ))) := by exact_mod_cast bcurve
    linarith only [bh',curve_mono u0 au h1]
  have score0 : 0≤score b j := by
    change 0≤b.lo*(b.rl*node b j+node b j^2*(b.c/2-node b (j+1)/(3*(1-node b (j+1)))))
    have n0 : 0≤node b j := by dsimp only [a] at al; exact_mod_cast al
    have c0 : 0≤b.c/2-node b (j+1)/(3*(1-node b (j+1))) := by
      dsimp only [U,a] at cv
      exact_mod_cast cv
    positivity
  have e0 : 0≤E := (Real.exp_pos _).le.trans (SmallMassGrid.negExp_sound _ score0)
  let A := (b.hi:ℝ)/(3*(1-U))*E
  have hcell (u : ℝ) (hu : u∈Icc L U) : g u ≤ u^3*A := by
    have t0 := al.trans hu.1
    have t1 := hu.2.trans_lt u1
    have ss : S u = W*u^2*(u/(3*(1-u))) := by dsimp [S]; ring
    have denpos : 0<3*(1-U) := by positivity [show 0<1-U by linarith]
    have denpos' : 0<3*(1-u) := by positivity [show 0<1-u by linarith]
    have su : S u ≤ u^3*((b.hi:ℝ)/(3*(1-U))) := by
      dsimp only [S]; rw [mul_comm W,mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div₀ (by linarith) hWu denpos (by linarith only [hu.2])
    have hdec : (score b j:ℝ) ≤ X*u+C*u^2/2-S u := by
      have hl : 0≤(b.rl:ℝ)*L+L^2*((b.c:ℝ)/2-U/(3*(1-U))) := by positivity
      have sq := pow_le_pow_left₀ al hu.1 2
      have rel := mul_le_mul_of_nonneg_left (curve_mono t0 hu.2 u1) (mul_nonneg W0 (sq_nonneg u))
      have lin := mul_le_mul_of_nonneg_left hu.1 r0
      have cur := mul_le_mul_of_nonneg_right sq cv
      have xx := mul_le_mul_of_nonneg_right hX t0
      have cc := mul_le_mul_of_nonneg_right hC (sq_nonneg u)
      have mm := mul_le_mul_of_nonneg_right hWl hl
      have ss' : (score b j:ℝ)=(b.lo:ℝ)*((b.rl:ℝ)*L+L^2*((b.c:ℝ)/2-U/(3*(1-U)))) := by
        dsimp only [score,L,U,a,curve]; push_cast; rfl
      rw [ss',ss]
      nlinarith only [mm,rel,xx,cc,mul_le_mul_of_nonneg_left (add_le_add lin cur) W0]
    have he := (Real.exp_le_exp.mpr (by linarith only [hdec] :
      -X*u-C*u^2/2+S u ≤ -(score b j:ℝ))).trans (SmallMassGrid.negExp_sound _ score0)
    exact (mul_le_mul su he (Real.exp_pos _).le
      (mul_nonneg (pow_nonneg t0 3) (div_nonneg (W0.trans hWu) denpos.le))).trans_eq (by dsimp [A]; ring)
  have H := intervalIntegral.integral_mono_on ad (hi j hj)
    (show IntervalIntegrable (fun u : ℝ => u^3*A) volume L U from (by fun_prop : Continuous (fun u : ℝ => u^3*A)).intervalIntegrable _ _) hcell
  apply H.trans_eq
  rw [intervalIntegral.integral_mul_const,integral_pow]
  dsimp only [A,U,L,a,E,area,step]; push_cast; ring


theorem excludes (b : Box) (valid : Valid b) {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1≤a)
    (hstats : let q := reciprocalFamily a ζ
      let W := ∑j,‖q j‖^2
      let X := (∑ j,q j).re
      let C := (∑ j,q j^2).re
      let V := Real.sqrt W+‖∑j,q j‖
      (b.lo:ℝ)≤W ∧ W≤(b.hi:ℝ) ∧ (b.rl:ℝ)*W≤X ∧ X≤(b.ru:ℝ)*W ∧
        (b.c:ℝ)*W≤C ∧ V≤(b.v:ℝ) ∧ a*Real.exp (1-a)≤(b.p:ℝ) ∧
        (∑ j,(q j).im^2)≤9/100*W) : False := by
  let q := reciprocalFamily a ζ
  let W := ∑j,‖q j‖^2
  let X := (∑ j,q j).re
  let C := (∑ j,q j^2).re
  let V := Real.sqrt W+‖∑j,q j‖
  obtain ⟨blo,bhi,brl,bru,bc,bv,bp,bj⟩ := hstats
  change (b.lo:ℝ)≤W at blo
  change W≤(b.hi:ℝ) at bhi
  change (b.rl:ℝ)*W≤X at brl
  change X≤(b.ru:ℝ)*W at bru
  change (b.c:ℝ)*W≤C at bc
  change V≤(b.v:ℝ) at bv
  obtain ⟨b0,r0,c0,h0,h1,bcurve,rd,sl,gd,v0,p0,cost⟩ := (show Valid b from valid)
  let h : ℝ := b.h
  have hh : 0<h := by dsimp only [h]; exact_mod_cast h0
  have hh1 : h<1 := by dsimp only [h]; exact_mod_cast h1
  have hw : 0<(b.lo:ℝ) := by exact_mod_cast b0
  have hW := hw.trans_le blo
  have hV : 0≤V := by dsimp only [V]; positivity
  have rcast : 0≤(b.rl:ℝ) := by exact_mod_cast r0
  have ccast : 0≤(b.c:ℝ) := by exact_mod_cast c0
  have bvc : 0≤(b.v:ℝ) := by exact_mod_cast v0
  have bpc : 0≤(b.p:ℝ) := by exact_mod_cast p0
  have cast_rad : (rad b:ℝ)=(h^2-2*(b.ru:ℝ)*h)/(2*(1+h)) := by simp [rad,h]
  have cast_slope : (slope b:ℝ)=(h^2+2*h-2*(b.ru:ℝ))/(2*(1+h)^2) := by simp [slope,h]
  have cast_far : (far b:ℝ)=(b.rl:ℝ)*h+(b.c:ℝ)*h^2/2 := by simp [far,h]
  have cast_gd : (gaussDen b:ℝ)=(b.rl:ℝ)+h*(b.c:ℝ) := by simp [gaussDen,h]
  have rd' : 0≤(rad b:ℝ) := by exact_mod_cast rd
  have sl' : 0<(slope b:ℝ) := by exact_mod_cast sl
  have gd' : 0<(gaussDen b:ℝ) := by exact_mod_cast gd
  have fr' : 0≤(far b:ℝ) := by rw [cast_far]; positivity
  have hrad : (b.lo:ℝ)*(rad b:ℝ) ≤ (W*h^2-2*X*h)/(2*(1+h)) := by
    apply (mul_le_mul_of_nonneg_right blo rd').trans
    rw [cast_rad,←mul_div_assoc,div_le_div_iff_of_pos_right (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right bru hh.le]
  have hsl : (b.lo:ℝ)*(slope b:ℝ) ≤ (W*h^2+2*W*h-2*X)/(2*(1+h)^2) := by
    apply (mul_le_mul_of_nonneg_right blo sl'.le).trans
    rw [cast_slope,←mul_div_assoc,div_le_div_iff_of_pos_right (by positivity)]
    nlinarith only [bru]
  have hfar : (b.lo:ℝ)*(far b:ℝ)≤h*X+C*h^2/2 := by
    apply (mul_le_mul_of_nonneg_right blo fr').trans
    rw [cast_far]
    nlinarith only [mul_le_mul_of_nonneg_left brl hh.le,mul_le_mul_of_nonneg_right bc (sq_nonneg h)]
  have hgd : (b.lo:ℝ)*(gaussDen b:ℝ) ≤ X+h*C := by
    apply (mul_le_mul_of_nonneg_right blo gd'.le).trans
    rw [cast_gd]
    nlinarith only [brl,mul_le_mul_of_nonneg_left bc hh.le]
  have exp_bound (x : ℚ) (hx : 0≤(x:ℝ)) {t : ℝ} (ht : (x:ℝ)≤t) :
      Real.exp (-t) ≤ (SmallMassGrid.negExp x:ℝ) :=
    (Real.exp_le_exp.mpr (neg_le_neg ht)).trans (SmallMassGrid.negExp_sound _ (by exact_mod_cast hx))
  have E₁ := exp_bound (b.lo*rad b) (by push_cast; positivity) (by simpa using hrad)
  have E₂ := exp_bound (b.lo*far b) (by push_cast; positivity) (by simpa using hfar)
  have tail₁ := div_le_div₀ ((Real.exp_pos _).le.trans E₁) E₁ (mul_pos hw sl') hsl
  have tail₂ := div_le_div₀ ((Real.exp_pos _).le.trans E₂) E₂ (mul_pos hw gd') hgd
  have integral := integral_bound_of_shape b b0 r0 c0 h0 h1 bcurve blo bhi brl bc
  have hphys := v.finite_window_narrow_scalar_test endpoint_gaussian_sector (by omega) ζ hζ hh le_rfl hh1
    (hh1.le.trans ha) bj ((mul_pos hw sl').trans_le hsl)
  change 89/100≤V/((m:ℝ)+1)*(a*Real.exp (1-a))+V*(_+_+_+_) at hphys
  rw [intervalIntegral.integral_same,add_zero] at hphys
  have hn : (300:ℝ)≤(m:ℝ)+1 := by exact_mod_cast (show 300≤m+1 by omega)
  have ee := mul_le_mul (div_le_div₀ bvc bv (by norm_num : (0:ℝ)<300) hn) bp
      (mul_nonneg (le_trans (by norm_num) ha) (Real.exp_pos _).le) (div_nonneg bvc (by norm_num))
  have sum0 : 0≤((∑ j ∈ Finset.range count, step b j : ℚ):ℝ) := by
    apply le_trans _ integral
    apply intervalIntegral.integral_nonneg hh.le
    intro t ht
    positivity [show 0<1-t by linarith only [ht.2,hh1],ht.1]
  have z₁ : 0≤(SmallMassGrid.negExp (b.lo*rad b):ℝ) := (Real.exp_pos _).le.trans
      (exp_bound _ (by push_cast; positivity) (by simpa using hrad))
  have z₂ : 0≤(SmallMassGrid.negExp (b.lo*far b):ℝ) := (Real.exp_pos _).le.trans
      (exp_bound _ (by push_cast; positivity) (by simpa using hfar))
  have ttotal := add_le_add (add_le_add integral tail₁) tail₂
  have nonneg := add_nonneg (add_nonneg sum0 (div_nonneg z₁ (mul_pos hw sl').le)) (div_nonneg z₂ (mul_pos hw gd').le)
  have htot := add_le_add ee ((mul_le_mul_of_nonneg_left ttotal hV).trans (mul_le_mul_of_nonneg_right bv nonneg))
  have hcost : (bound b:ℝ)<((89/100:ℚ):ℝ) := Rat.cast_lt.mpr cost
  dsimp only [bound] at hcost
  push_cast at hcost
  rw [show -(h*X+C*h^2/2) = -h*X-C*h^2/2 by ring] at htot
  simp only [Rat.cast_sum] at htot
  exact (not_lt_of_ge (hphys.trans htot)) hcost

end Borcea.OuterWindow
