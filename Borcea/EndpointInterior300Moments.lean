import Borcea.EndpointCompactRadialAngular
import Borcea.EndpointMiddleScaledVariable

namespace Borcea.ScaledDrift
open BorceaVariance

def JointFloor (a X g j : ℝ) : Prop := ∀ l A G j₀ c L : ℝ,
  0≤l → l≤a → a≤A → g≤G → 0≤G → 0≤j₀ → j₀≤j → 0≤c → 0≤L → L^2≤299*c^2 →
  2*A*c≤1+l → 2*(l+l^2/(2*(1+l))*j₀)*c≤1+A+A*G/(1729/100) →
  (1+A+A*G/(1729/100))*c<1+(l+l^2/(2*(1+l))*j₀)*c^2 → L≤X

theorem joint_floor_stats {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    let q := reciprocalFamily a ζ
    let W := ∑k,‖q k‖^2
    let X := Real.sqrt W
    let R := ∑k,(q k).re
    let J := ∑k,(q k).im^2
    0<W → JointFloor a X (R/X) (J/W) := by
  intro q W X R J wp l A G jl c L lp la aA gG Gp jlp jlj cp Lp LL m₁ m₂ m₃
  let Y := Real.sqrt (m:ℝ)
  let U := ∑k,‖q k‖
  let s := X/Y
  let r := U/(m:ℝ)
  let k := a^2/(2*(1+a))
  let k₀ := l^2/(2*(1+l))
  let b := 1+A+A*G/(1729/100)
  let e := l+k₀*jl
  have mp : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have mr : (299:ℝ)≤m := by exact_mod_cast hm
  have ap := v.radius_pos
  have yp : 0<Y := Real.sqrt_pos.mpr mp
  have xp : 0<X := Real.sqrt_pos.mpr wp
  have yy : Y^2=(m:ℝ) := Real.sq_sqrt mp.le
  have xx : X^2=W := Real.sq_sqrt wp.le
  have gy : 1729/100≤Y := (Real.le_sqrt (by norm_num) mp.le).mpr (by linarith only [mr])
  have xy : s*Y=X := div_mul_cancel₀ _ yp.ne'
  have rU : r*(m:ℝ)=U := div_mul_cancel₀ _ mp.ne'
  have un : 0≤U := Finset.sum_nonneg fun k _=>norm_nonneg _
  have rn : 0≤r := div_nonneg un mp.le
  have sn : 0≤s := div_nonneg xp.le yp.le
  have rley : r≤s := by
    have cs := sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun k=>‖q k‖)
    simp only [Finset.card_univ,Fintype.card_fin] at cs
    change U^2≤(m:ℝ)*W at cs
    have h : U≤X*Y := (sq_le_sq₀ un (mul_nonneg xp.le yp.le)).mp (by rw [mul_pow,xx,yy,mul_comm];exact cs)
    apply (mul_le_mul_iff_left₀ mp).mp
    rw [rU,←yy,pow_two,←mul_assoc,xy]
    exact h
  have ks : k₀≤k := by
    dsimp only [k₀,k]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [pow_le_pow_left₀ lp la 2,mul_nonneg (mul_nonneg lp ap.le) (sub_nonneg.mpr la)]
  have k0 : 0≤k₀ := by dsimp [k₀];positivity
  have k1 : 0≤k := by dsimp [k];positivity
  have e0 : 0≤e := add_nonneg lp (mul_nonneg k0 jlp)
  by_contra! hx
  have sc : s≤c := by
    apply (div_le_iff₀ yp).mpr
    apply (sq_le_sq₀ xp.le (mul_nonneg cp yp.le)).mp
    rw [mul_pow,yy]
    nlinarith only [pow_le_pow_left₀ xp.le hx.le 2,LL,mul_le_mul_of_nonneg_right mr (sq_nonneg c)]
  have jy := (le_div_iff₀ wp).mp jlj
  have jw : jl*W≤J := jy
  have jr : k₀*jl*W≤k*J := by
    have j0 : 0≤J := Finset.sum_nonneg fun _ _=>sq_nonneg _
    nlinarith only [mul_le_mul_of_nonneg_left jw k0,mul_le_mul_of_nonneg_right ks j0]
  have p := v.compact_radial_angular_slack (by omega) ζ hζ
  change ((m:ℝ)-U)*((m:ℝ)-a*U)+k*(m:ℝ)*J≤a*(m:ℝ)*R at p
  have sW : s^2*(m:ℝ)=W := by rw [←yy,←mul_pow,xy,xx]
  have gR := (div_le_iff₀ xp).mp gG
  have rG : R/(m:ℝ)≤G*s/(1729/100) := by
    rw [div_le_div_iff₀ mp (by norm_num)]
    have H := mul_le_mul_of_nonneg_left gy (mul_nonneg (mul_nonneg Gp sn) yp.le)
    have t : G*s*Y≤G*X := by rw [mul_assoc,xy]
    nlinarith only [H,mul_le_mul_of_nonneg_right gR (by norm_num : (0:ℝ)≤1729/100),
      congrArg (fun u:ℝ=>G*s*u) yy,congrArg (fun u:ℝ=>G*u*(1729/100)) xy]
  have scalar : (1-r)*(1-a*r)+k₀*jl*s^2≤a*(R/(m:ℝ)) := by
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos mp)).mp
    have rhs : (R/(m:ℝ))*(m:ℝ)^2=R*m := by field_simp
    nlinarith only [p,mul_le_mul_of_nonneg_right jr mp.le,congrArg (fun u:ℝ=>u*(m:ℝ)) rU,
      congrArg (fun u:ℝ=>a*u*(m:ℝ)) rU,congrArg (fun u:ℝ=>a*u^2) rU,
      congrArg (fun u:ℝ=>k₀*jl*u*(m:ℝ)) sW,congrArg (fun u:ℝ=>a*u) rhs]
  have rs : (1-s)*(1-a*s)≤(1-r)*(1-a*r) := by
    have H : a*(r+s)≤1+a := by
      have hh := mul_le_mul (show a≤A from aA) (show r+s≤2*c by linarith only [rley,sc])
        (add_nonneg rn sn) (lp.trans (la.trans aA))
      nlinarith only [hh,m₁,la]
    nlinarith only [mul_nonneg (sub_nonneg.mpr rley) (sub_nonneg.mpr H)]
  have tip : 1-b*s+e*s^2≤0 := by
    dsimp only [b,e]
    nlinarith only [scalar,rs,mul_le_mul_of_nonneg_left rG ap.le,mul_le_mul_of_nonneg_right aA sn,
      mul_le_mul_of_nonneg_right la (sq_nonneg s),
      mul_le_mul_of_nonneg_right aA (div_nonneg (mul_nonneg Gp sn) (by norm_num : (0:ℝ)≤1729/100))]
  change 2*e*c≤b at m₂
  change b*c<1+e*c^2 at m₃
  have slope : 0≤b-e*(s+c) := by nlinarith only [m₂,mul_le_mul_of_nonneg_left sc e0]
  nlinarith only [m₃,tip,mul_nonneg (sub_nonneg.mpr sc) slope]

end Borcea.ScaledDrift
