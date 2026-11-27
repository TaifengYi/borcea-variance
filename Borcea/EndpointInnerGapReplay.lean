import Borcea.EndpointInnerLowWindow300
import Borcea.EndpointInnerAnnulusLinearFloor

namespace Borcea
open BorceaVariance Set MeasureTheory

private theorem physical_gap_cell {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hlo : 1/300≤(mean (reciprocalFamily a ζ)).re)
    (hhi : (mean (reciprocalFamily a ζ)).re≤1/100)
    {l u p K Z b B c e h F φ d γ E₁ E₂ : ℝ}
    (hal : l≤a) (hau : a≤u) (hl : 0<l) (hk : 0<K)
    (hZ : 0<Z) (hZm : Z*K≤(m:ℝ) ∨ Z*u^2≤9) (hb : 0≤b) (hbs : 1≤b^2*Z)
    (_hB : 0≤B) (hv : b+B≤e)
    (hc : 54/100≤c) (hc1 : 4*(1+l)*K≤100*l*(1-c))
    (hh : 0<h) (hh1 : h<1) (hhl : h≤l)
    (hf : 0<F) (hφ : 0≤φ) (hd : 0<d) (hg : 0<γ)
    (hcurv : F+h/(3*(1-h))≤c/2+(1/300)/h)
    (hφ' : 2*(1+h)*φ≤h^2-2*(K/100)*h) (hd' : 2*(1+h)^2*d≤h^2+2*h-2*(K/100))
    (hγ : γ≤1/300+h*c) (e₁ : Real.exp (-(Z*φ))≤E₁)
    (e₂ : Real.exp (-(Z*((1/300)*h+c*h^2/2)))≤E₂)
    (hF : (m:ℝ)≤K*(∑j,‖reciprocalFamily a ζ j‖^2))
    (nB : ‖∑j,reciprocalFamily a ζ j‖≤B*(∑j,‖reciprocalFamily a ζ j‖^2))
    (hp : (Real.sqrt (∑j,‖reciprocalFamily a ζ j‖^2)+‖∑j,reciprocalFamily a ζ j‖)/((m:ℝ)+1)*(a*Real.exp (1-a))≤p)
    (budget : p+e*(1/(6*(1-h)*F^2)+E₁/d+E₂/γ)<85/100) : False := by
  let q := reciprocalFamily a ζ
  let W := ∑j,‖q j‖^2
  let J := ∑j,(q j).im^2
  let M := ∑j,q j
  let C := (∑j,q j^2).re
  have hm0 : 0<m := by omega
  have hmR : (299:ℝ)≤m := by exact_mod_cast hm
  have hmp : 0<(m:ℝ) := by positivity
  change (m:ℝ)≤K*W at hF
  have hW : Z≤W := by
    rcases hZm with hZm|hZm
    · exact le_of_mul_le_mul_left (by nlinarith only [hmR,hZm,hF] : K*Z≤K*W) hk
    · have H := v.window_mass_nine hm ζ hζ
      change 9≤a^2*W at H
      apply (mul_le_mul_iff_right₀ (sq_pos_of_pos v.radius_pos)).mp
      nlinarith only [H,hZm,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v.radius_pos.le hau 2) hZ.le]
  have hW0 := hZ.trans_le hW
  obtain ⟨hWm,_,hR,hJ,hC,_,hN⟩ := v.gaussian_reciprocal_moments hm0 ζ hζ
  change W≤(m:ℝ) at hWm
  change 0≤M.re at hR
  change C=W-2*J at hC
  change a*J≤2*(1+a)*M.re at hJ
  change a*‖M‖^2≤2*(m:ℝ)*M.re at hN
  change (∑j,(q j).re)/(m:ℝ)≤1/100 at hhi
  change 1/300≤(∑j,(q j).re)/(m:ℝ) at hlo
  rw [←Complex.re_sum,div_le_iff₀ hmp] at hhi
  rw [←Complex.re_sum,le_div_iff₀ hmp] at hlo
  change M.re≤_ at hhi
  change _≤M.re at hlo
  have dr : M.re≤K/100*W := by linarith only [hhi,hF]
  have cj : c*W≤C := by
    have H : (1-c)*100-4*K≥0 := by
      by_contra! h
      nlinarith only [mul_neg_of_pos_of_neg hl h,hc1,hk]
    have L : 4*(1+a)*K≤100*a*(1-c) := by
      nlinarith only [hc1,mul_nonneg (sub_nonneg.mpr hal) H]
    have p := mul_le_mul_of_nonneg_right L hW0.le
    have x := mul_le_mul_of_nonneg_left dr (show 0≤2*(1+a) by linarith only [hl,hal])
    apply (mul_le_mul_iff_right₀ v.radius_pos).mp
    rw [hC]
    nlinarith only [p,hJ,x]
  change ‖M‖≤B*W at nB
  have sB : Real.sqrt W≤b*W := by
    apply (Real.sqrt_le_left (mul_nonneg hb hW0.le)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hW (sq_nonneg b),hbs,
      mul_le_mul_of_nonneg_right (hbs.trans (mul_le_mul_of_nonneg_left hW (sq_nonneg b))) hW0.le]
  apply v.inner_low_window_exclusion hm ζ hζ hh hh1 (hhl.trans hal) hZ (by linarith only [hc])
      (by norm_num : (0:ℝ)≤1/300) hf hφ hd hg hcurv hφ' hd' hγ e₁ e₂ budget
  refine ⟨hW,by linarith only [hlo,hWm],dr,cj,?_,?_,?_⟩
  · change Real.sqrt W+‖M‖≤e*W
    linarith only [sB,nB,mul_le_mul_of_nonneg_right hv hW0.le]
  · exact hp
  · change J≤23/100*W
    linarith only [cj,hC,mul_le_mul_of_nonneg_right hc hW0.le]

namespace InnerLowWindowCell

def GapValid (w : InnerLowWindowCell) (p : ℚ) (m₀ : ℕ) : Prop :=
  0<w.l ∧ 0<w.k ∧ 0<w.z ∧ (w.z*w.k≤(m₀:ℚ) ∨ w.z*w.u^2≤9) ∧
  0≤w.b ∧ 1≤w.b^2*w.z ∧ 0≤w.n ∧
  54/100≤w.c ∧
  4*(1+w.l)*w.k≤100*w.l*(1-w.c) ∧ 0<w.h ∧ w.h<1 ∧ w.h≤w.l ∧
  0<w.f ∧ 0≤w.rad ∧ 0<w.slope ∧ 0<w.gauss ∧
  w.f+w.h/(3*(1-w.h))≤w.c/2+(1/300)/w.h ∧
  p+(w.b+w.n)*(1/(6*(1-w.h)*w.f^2)+
    SmallMassGrid.negExp (w.z*w.rad)/w.slope+SmallMassGrid.negExp w.expo/w.gauss)<85/100

instance (w : InnerLowWindowCell) (p : ℚ) (m₀ : ℕ) : Decidable (w.GapValid p m₀) := by unfold GapValid; infer_instance

theorem excludesGap (w : InnerLowWindowCell) {p : ℚ} {m₀ : ℕ} (hw : w.GapValid p m₀) {m : ℕ} (hm : 299≤m) (hc₀ : m₀≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hlo : 1/300≤(mean (reciprocalFamily a ζ)).re)
    (hhi : (mean (reciprocalFamily a ζ)).re≤1/100)
    (hal : (w.l:ℝ)≤a) (hau : a≤(w.u:ℝ))
    (hF : (m:ℝ)≤(w.k:ℝ)*(∑j,‖reciprocalFamily a ζ j‖^2))
    (nB : ‖∑j,reciprocalFamily a ζ j‖≤(w.n:ℝ)*(∑j,‖reciprocalFamily a ζ j‖^2))
    (hp : (Real.sqrt (∑j,‖reciprocalFamily a ζ j‖^2)+‖∑j,reciprocalFamily a ζ j‖)/((m:ℝ)+1)*(a*Real.exp (1-a))≤(p:ℝ)) : False := by
  obtain ⟨l,k,z0,zk,b0,b,n0,c,cc,h,h1,hl,f,rd,sl,ga,curve,budget⟩ := hw
  have cast_le {x y : ℚ} (a : x≤y) : (x:ℝ)≤(y:ℝ) := Rat.cast_le.mpr a
  have cast_lt {x y : ℚ} (a : x<y) : (x:ℝ)<(y:ℝ) := Rat.cast_lt.mpr a
  apply physical_gap_cell hm v ζ hζ hlo hhi (h:=w.h) (F:=w.f) (e:=((w.b+w.n:ℚ):ℝ))
    (p:=p) (K:=w.k) (Z:=w.z) (b:=w.b) (B:=w.n) (c:=w.c)
    (φ:=w.rad) (d:=w.slope) (γ:=w.gauss)
    (E₁:=(SmallMassGrid.negExp (w.z*w.rad):ℝ)) (E₂:=(SmallMassGrid.negExp w.expo:ℝ))
    hal hau (by exact_mod_cast l) (by exact_mod_cast k)
    (by exact_mod_cast z0) (by
      rcases zk with H|H
      · left; exact (show (w.z:ℝ)*(w.k:ℝ)≤(m₀:ℝ) by exact_mod_cast H).trans (by exact_mod_cast hc₀)
      · right; exact_mod_cast H)
    (by exact_mod_cast b0) (by exact_mod_cast b)
    (by exact_mod_cast n0) (by push_cast; exact le_rfl)
    (by have H := cast_le c; push_cast at H; exact H) (by exact_mod_cast cc) (by exact_mod_cast h) (by exact_mod_cast h1)
    (by exact_mod_cast hl) (by exact_mod_cast f) (by exact_mod_cast rd) (by exact_mod_cast sl)
    (by exact_mod_cast ga) (by have H := cast_le curve; push_cast at H; exact H)
  · have H : 2*(1+w.h)*w.rad = w.h^2-2*(w.k/100)*w.h := by
      dsimp [rad]; field_simp [show 1+w.h≠0 by linarith]
    exact_mod_cast H.le
  · have H : 2*(1+w.h)^2*w.slope=w.h^2+2*w.h-2*(w.k/100) := by
      dsimp [slope]; field_simp [show 1+w.h≠0 by linarith]
    exact_mod_cast H.le
  · apply le_of_eq
    simp [gauss]
  · exact_mod_cast SmallMassGrid.negExp_sound (w.z*w.rad) (mul_nonneg z0.le rd)
  · have eh : 0≤w.expo := by dsimp [expo]; positivity [show 0≤w.c by linarith only [c]]
    simpa [expo] using SmallMassGrid.negExp_sound w.expo eh
  · exact hF
  · exact nB
  · exact hp
  · have H := cast_lt budget
    push_cast at H ⊢
    exact H

end InnerLowWindowCell
end Borcea
