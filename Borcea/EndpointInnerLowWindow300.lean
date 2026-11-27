import Borcea.EndpointInnerLowWindow
import Borcea.EndpointInnerFifteenWindowStats

namespace Borcea
open BorceaVariance Set MeasureTheory

private theorem physical_window_cell {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hlo : 1/300≤(mean (reciprocalFamily a ζ)).re)
    (hhi : (mean (reciprocalFamily a ζ)).re≤1/100)
    {l u T K Z b B c e h F φ d γ E₁ E₂ : ℝ}
    (hal : l≤a) (hau : a≤u) (hl : 0<l) (ht : 0≤T) (ht1 : T≤1) (hauT : u*T≤1)
    (huT : u/100<(1-T)*(1-u*T)) (hk : 0<K) (hkT : 1≤K*T^2)
    (hZ : 0<Z) (hZm : Z*K≤(m:ℝ) ∨ Z*u^2≤9) (hb : 0≤b) (hbs : 1≤b^2*Z)
    (hB : 0≤B) (hBs : K^2≤50*l*B^2 ∨ (u≤3/20 ∧ (1/100+(3/5+(1+1/l)/50)*u)*K≤B)) (hv : b+B≤e)
    (hc : 54/100≤c) (hc1 : 4*(1+l)*K≤100*l*(1-c))
    (hh : 0<h) (hh1 : h<1) (hhl : h≤l)
    (hf : 0<F) (hφ : 0≤φ) (hd : 0<d) (hg : 0<γ)
    (hcurv : F+h/(3*(1-h))≤c/2+(1/300)/h)
    (hφ' : 2*(1+h)*φ≤h^2-2*(K/100)*h) (hd' : 2*(1+h)^2*d≤h^2+2*h-2*(K/100))
    (hγ : γ≤1/300+h*c) (e₁ : Real.exp (-(Z*φ))≤E₁)
    (e₂ : Real.exp (-(Z*((1/300)*h+c*h^2/2)))≤E₂)
    (budget : (1/17+1/6)+e*(1/(6*(1-h)*F^2)+E₁/d+E₂/γ)<85/100) : False := by
  let q := reciprocalFamily a ζ
  let W := ∑j,‖q j‖^2
  let J := ∑j,(q j).im^2
  let M := ∑j,q j
  let C := (∑j,q j^2).re
  have hm0 : 0<m := by omega
  have hmR : (299:ℝ)≤m := by exact_mod_cast hm
  have hmp : 0<(m:ℝ) := by positivity
  have hF := v.compact_slack_floor hm0 ζ hζ (d:=1/100) (c:=T) (K:=K) ht ht1
    ((mul_le_mul_of_nonneg_right hau ht).trans hauT) hk.le (by
      nlinarith only [huT,hau,mul_le_mul_of_nonneg_right hau (mul_nonneg (sub_nonneg.mpr ht1) ht)]) hkT hhi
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
  have nB : ‖M‖≤B*W := by
    rcases hBs with hBs|⟨hu,cap⟩
    swap
    · have N := v.window_fifteen_mean_size hm ζ hζ (by
        change (∑j,(q j).re)/(m:ℝ)≤1/100
        rw [←Complex.re_sum,div_le_iff₀ hmp]
        exact hhi) hl hal hau hu
      change ‖M‖≤_ at N
      have bp : 0≤1/100+(3/5+(1+1/l)/50)*u := by positivity [show 0≤u from hl.le.trans (hal.trans hau)]
      nlinarith only [N,mul_le_mul_of_nonneg_right hF bp,mul_le_mul_of_nonneg_right cap hW0.le]
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hB hW0.le) (by decide : (2:ℕ)≠0)).mp
    apply (mul_le_mul_iff_right₀ hl).mp
    nlinarith only [mul_le_mul_of_nonneg_right hal (sq_nonneg ‖M‖),hN,
      mul_le_mul_of_nonneg_left hhi hmp.le,pow_le_pow_left₀ hmp.le hF 2,mul_le_mul_of_nonneg_right hBs (sq_nonneg W)]
  have sB : Real.sqrt W≤b*W := by
    apply (Real.sqrt_le_left (mul_nonneg hb hW0.le)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hW (sq_nonneg b),hbs,
      mul_le_mul_of_nonneg_right (hbs.trans (mul_le_mul_of_nonneg_left hW (sq_nonneg b))) hW0.le]
  apply v.inner_low_window_exclusion hm ζ hζ hh hh1 (hhl.trans hal) hZ (by linarith only [hc])
      (by norm_num : (0:ℝ)≤1/300) hf hφ hd hg hcurv hφ' hd' hγ e₁ e₂ budget
  refine ⟨hW,by linarith only [hlo,hWm],dr,cj,?_,?_,?_⟩
  · change Real.sqrt W+‖M‖≤e*W
    linarith only [sB,nB,mul_le_mul_of_nonneg_right hv hW0.le]
  · exact adjoint_primitive_radius_price (K:=17) (by norm_num) (by linarith only [hmR])
      hW0.le hWm v.radius_pos (norm_nonneg _) hN (by linarith only [hhi])
  · change J≤23/100*W
    linarith only [cj,hC,mul_le_mul_of_nonneg_right hc hW0.le]

structure InnerLowWindowCell where
  l : ℚ
  u : ℚ
  t : ℚ
  k : ℚ
  z : ℚ
  b : ℚ
  n : ℚ
  c : ℚ
  h : ℚ
  f : ℚ

namespace InnerLowWindowCell

def rad (w : InnerLowWindowCell) := (w.h^2-2*(w.k/100)*w.h)/(2*(1+w.h))
def slope (w : InnerLowWindowCell) := (w.h^2+2*w.h-2*(w.k/100))/(2*(1+w.h)^2)
def gauss (w : InnerLowWindowCell) := 1/300+w.h*w.c
def expo (w : InnerLowWindowCell) := w.z*((1/300)*w.h+w.c*w.h^2/2)

def ValidAt (w : InnerLowWindowCell) (m₀ : ℕ) : Prop :=
  0<w.l ∧ 0≤w.t ∧ w.t≤1 ∧ w.u*w.t≤1 ∧ w.u/100<(1-w.t)*(1-w.u*w.t) ∧
  0<w.k ∧ 1≤w.k*w.t^2 ∧ 0<w.z ∧ (w.z*w.k≤(m₀:ℚ) ∨ w.z*w.u^2≤9) ∧
  0≤w.b ∧ 1≤w.b^2*w.z ∧ 0≤w.n ∧
  (w.k^2≤50*w.l*w.n^2 ∨ (w.u≤3/20 ∧ (1/100+(3/5+(1+1/w.l)/50)*w.u)*w.k≤w.n)) ∧ 54/100≤w.c ∧
  4*(1+w.l)*w.k≤100*w.l*(1-w.c) ∧ 0<w.h ∧ w.h<1 ∧ w.h≤w.l ∧
  0<w.f ∧ 0≤w.rad ∧ 0<w.slope ∧ 0<w.gauss ∧
  w.f+w.h/(3*(1-w.h))≤w.c/2+(1/300)/w.h ∧
  (1/17+1/6)+(w.b+w.n)*(1/(6*(1-w.h)*w.f^2)+
    SmallMassGrid.negExp (w.z*w.rad)/w.slope+SmallMassGrid.negExp w.expo/w.gauss)<85/100

abbrev Valid (w : InnerLowWindowCell) := w.ValidAt 299

instance (w : InnerLowWindowCell) (m₀ : ℕ) : Decidable (w.ValidAt m₀) := by unfold ValidAt; infer_instance

theorem excludesAt (w : InnerLowWindowCell) {m₀ : ℕ} (hw : w.ValidAt m₀) {m : ℕ} (hm : 299≤m) (hc₀ : m₀≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hlo : 1/300≤(mean (reciprocalFamily a ζ)).re)
    (hhi : (mean (reciprocalFamily a ζ)).re≤1/100)
    (hal : (w.l:ℝ)≤a) (hau : a≤(w.u:ℝ)) : False := by
  obtain ⟨l,t,t1,ut,ut',k,kt,z0,zk,b0,b,n0,n,c,cc,h,h1,hl,f,rd,sl,ga,curve,budget⟩ := hw
  have cast_le {x y : ℚ} (a : x≤y) : (x:ℝ)≤(y:ℝ) := Rat.cast_le.mpr a
  have cast_lt {x y : ℚ} (a : x<y) : (x:ℝ)<(y:ℝ) := Rat.cast_lt.mpr a
  apply physical_window_cell hm v ζ hζ hlo hhi (h:=w.h) (F:=w.f) (e:=((w.b+w.n:ℚ):ℝ))
    (T:=w.t) (K:=w.k) (Z:=w.z) (b:=w.b) (B:=w.n) (c:=w.c)
    (φ:=w.rad) (d:=w.slope) (γ:=w.gauss)
    (E₁:=(SmallMassGrid.negExp (w.z*w.rad):ℝ)) (E₂:=(SmallMassGrid.negExp w.expo:ℝ))
    hal hau (by exact_mod_cast l) (by exact_mod_cast t) (by exact_mod_cast t1)
    (by exact_mod_cast ut) (by exact_mod_cast ut') (by exact_mod_cast k) (by exact_mod_cast kt)
    (by exact_mod_cast z0) (by
      rcases zk with H|H
      · left; exact (show (w.z:ℝ)*(w.k:ℝ)≤(m₀:ℝ) by exact_mod_cast H).trans (by exact_mod_cast hc₀)
      · right; exact_mod_cast H)
    (by exact_mod_cast b0) (by exact_mod_cast b)
    (by exact_mod_cast n0) (by
      rcases n with H|⟨U,N⟩
      · left; exact_mod_cast H
      · right
        have U' := cast_le U
        have N' := cast_le N
        push_cast at U' N'
        exact ⟨U',N'⟩) (by push_cast; exact le_rfl)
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
  · have H := cast_lt budget
    push_cast at H ⊢
    exact H

theorem excludes (w : InnerLowWindowCell) (hw : w.Valid) {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hlo : 1/300≤(mean (reciprocalFamily a ζ)).re)
    (hhi : (mean (reciprocalFamily a ζ)).re≤1/100)
    (hal : (w.l:ℝ)≤a) (hau : a≤(w.u:ℝ)) : False :=
  w.excludesAt hw hm hm v ζ hζ hlo hhi hal hau

end InnerLowWindowCell

end Borcea

