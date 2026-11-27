import Borcea.EndpointOuterPositiveStats
import Borcea.EndpointOuterPositiveAnalytic
import Borcea.EndpointHundredthCompactMoments
import Borcea.EndpointMiddleLowAdjoint5000

namespace Borcea.OuterPositive
open BorceaVariance

private theorem price_cap {a l : ℝ} {k : ℕ} {P : ℝ} (hl : 1≤l) (ha : l≤a) (hk : (k:ℝ)=l-1)
    (hp : 0≤P) (hE : l≤P*((2718/1000:ℝ)^k)) : a*Real.exp (1-a)≤P := by
  have e : (2718/1000:ℝ)^k≤Real.exp ((k:ℝ)) := by
    rw [show (k:ℝ)=(k:ℝ)*1 by ring,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) k
  have hL : l≤P*Real.exp ((k:ℝ)) := hE.trans (mul_le_mul_of_nonneg_left e hp)
  have ex := Real.add_one_le_exp (a-l)
  have H := mul_le_mul hL ex (by linarith only [ha] : 0≤(a-l)+1) (mul_nonneg hp (Real.exp_pos _).le)
  rw [show 1-a=-(a-1) by ring,Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),
    show a-1=(k:ℝ)+(a-l) by linarith only [hk],Real.exp_add]
  nlinarith only [H,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr ha)]

theorem primitive_cap {b : Region} {a : ℝ} (ba : 2≤b.a.lo) (ha : (b.a.lo:ℝ)≤a) :
    a*Real.exp (1-a)≤(primitiveMax b:ℝ) := by
  unfold primitiveMax
  split_ifs with h5 h4 h3
  · norm_num;exact price_cap (k:=4) (l:=5) (by norm_num) ((by exact_mod_cast h5 : (5:ℝ)≤(b.a.lo:ℝ)).trans ha) (by norm_num) (by norm_num) (by norm_num)
  · norm_num; apply price_cap (k:=3) (l:=4) (by norm_num) ((by exact_mod_cast h4 : (4:ℝ)≤(b.a.lo:ℝ)).trans ha) (by norm_num) (by norm_num)
    norm_num
  · norm_num;exact price_cap (k:=2) (l:=3) (by norm_num) ((by exact_mod_cast h3 : (3:ℝ)≤(b.a.lo:ℝ)).trans ha) (by norm_num) (by norm_num) (by norm_num)
  · norm_num;exact price_cap (k:=1) (l:=2) (by norm_num) ((by exact_mod_cast ba : (2:ℝ)≤(b.a.lo:ℝ)).trans ha) (by norm_num) (by norm_num) (by norm_num)

theorem excludes_covered (b : Region) (covered : Covered b)
    {m : ℕ} (hm : 299≤m) {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (data : let q := reciprocalFamily a ζ
      let W := ∑j,‖q j‖^2
      let M := ∑j,q j
      let j := (∑l,(q l).im^2)/W
      let r := M.re/W
      Stats a W r j m ‖M‖ ∧ InBox b a W r j) : False := by
  let q := reciprocalFamily a ζ
  let W := ∑l,‖q l‖^2
  let M := ∑l,q l
  let J := ∑l,(q l).im^2
  let r := M.re/W
  let j := J/W
  have hs : Stats a W r j m ‖M‖ := data.1
  obtain ⟨d,inside,branch⟩ := covered a W r j data.2
  have wd : r*W=M.re := div_mul_cancel₀ _ hs.wp.ne'
  have jd : j*W=J := div_mul_cancel₀ _ hs.wp.ne'
  rcases branch with bad|⟨t,g⟩
  · obtain ⟨ba,bw,br,bj,proof⟩ := bad
    obtain ⟨l,u,x⟩ := region_stats hs inside ba bw br bj
    rcases proof with hm'|hj
    · have h := (Rat.cast_lt (K:=ℝ)).mpr hm'; linarith only [h,l,u]
    · have h := (Rat.cast_lt (K:=ℝ)).mpr hj;linarith only [h,x,inside.2.2.2.1]
  have good := g
  obtain ⟨bw,br,bj,ba,hroot,hsq,hn,hnsq,_⟩ := g
  obtain ⟨ml,mu,ju⟩ := region_stats hs inside ba bw br bj
  obtain ⟨A,B,R,I⟩ := inside
  have n0 : 0≤(t.moment:ℝ) := by exact_mod_cast hn
  have root0 : 0≤(t.root:ℝ) := by exact_mod_cast hroot
  have al0 : 0<(d.a.lo:ℝ) := by linarith only [(show (2:ℝ)≤(d.a.lo:ℝ) by exact_mod_cast ba)]
  have r0 := hs.rp
  have w0 := hs.wp
  have mm : 0≤(massHi d:ℝ) := (Nat.cast_nonneg (α:=ℝ) m).trans mu
  have N : ‖M‖≤(t.moment:ℝ) := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) n0 (by decide : (2:ℕ)≠0)).mp
    apply (mul_le_mul_iff_right₀ al0).mp
    have s' : 2*(massHi d:ℝ)*(d.r.hi:ℝ)*(d.w.hi:ℝ)≤(d.a.lo:ℝ)*(t.moment:ℝ)^2 := by exact_mod_cast hnsq
    have p := mul_le_mul mu (mul_le_mul R.2 B.2 w0.le (r0.trans R.2)) (mul_nonneg r0 w0.le) mm
    nlinarith only [hs.moment,mul_le_mul_of_nonneg_right A.1 (sq_nonneg ‖M‖),s',p]
  have rt : Real.sqrt W≤(t.root:ℝ) := (Real.sqrt_le_left root0).mpr (B.2.trans (by exact_mod_cast hsq))
  have V : Real.sqrt W+‖M‖≤((t.root+t.moment:ℚ):ℝ) := by push_cast;linarith only [rt,N]
  apply excludes good hm v ζ hζ A.1
  refine ⟨B.1,B.2,?_,?_,?_,V,?_,?_⟩
  · simpa only [wd] using mul_le_mul_of_nonneg_right R.1 w0.le
  · simpa only [wd] using mul_le_mul_of_nonneg_right R.2 w0.le
  · have hC := (v.gaussian_reciprocal_moments (by omega) ζ hζ).2.2.2.2.1
    change (∑l,q l^2).re=W-2*J at hC
    change (curveFloor d:ℝ)*W≤(∑l,q l^2).re
    rw [hC]
    have hj := mul_le_mul_of_nonneg_right hs.jm w0.le
    have hju := mul_le_mul_of_nonneg_right ju w0.le
    simp only [curveFloor,Rat.cast_max,Rat.cast_div,Rat.cast_ofNat,Rat.cast_sub,Rat.cast_one,Rat.cast_mul,max_mul_of_nonneg _ _ w0.le,max_le_iff]
    constructor <;> nlinarith only [hj,hju,jd]
  · have mlp : 0<(massLo d:ℝ)+1 := by
      have l' : (299:ℝ)≤(massLo d:ℝ) := by simp [massLo]
      linarith only [l']
    have P := primitive_cap ba A.1
    have S : 0≤((t.root+t.moment:ℚ):ℝ) := by push_cast;linarith
    have H := mul_le_mul (div_le_div₀ S V mlp (by linarith only [ml] : (massLo d:ℝ)+1≤(m:ℝ)+1)) P
      (mul_nonneg v.radius_pos.le (Real.exp_pos _).le) (div_nonneg S mlp.le)
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_add,Rat.cast_one] using H
  · change J≤23/100*W
    nlinarith only [mul_le_mul_of_nonneg_right hs.jm w0.le,jd]

end Borcea.OuterPositive
