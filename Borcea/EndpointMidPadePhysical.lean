import Borcea.EndpointMidPadeGrid
import Borcea.EndpointMidModerateMass
import Borcea.EndpointOuterPadeMoments

namespace Borcea.MidPade
open BorceaVariance OuterPade

theorem drift_lower (b : Box) {a k μ j : ℝ} (inc : Inside b a k j)
    (ab : 3/2≤(b.al:ℝ)) (ua : a≤9/4) (kb : 0≤(b.kl:ℝ)) (jb : 0≤(b.jl:ℝ))
    (hμ : 1/100≤μ) (km : k-1≤μ)
    (angle : j*k≤(2+2/a)*(a*μ))
    :
    0≤(drift (profile b):ℝ) ∧ (drift (profile b):ℝ)≤a*μ := by
  obtain ⟨al,au,kl,ku,jl,ju⟩ := inc
  have b0 : 0<(b.al:ℝ) := by linarith only [ab]
  have ap := b0.trans_le al
  have aU := ap.trans_le au
  have kn := kb.trans kl
  have jn := jb.trans jl
  have mp : 0≤μ := by linarith only [hμ]
  have ang : 0<(angular b:ℝ) := by dsimp only [angular];push_cast;positivity
  have den : 0<2-1/(b.au:ℝ) := by
    have h : 1/(b.au:ℝ)≤1 := (div_le_one aU).mpr (by linarith only [ab,al,au])
    linarith only [h]
  have jmul := mul_le_mul jl kl kb jn
  have small : ¬4≤b.al := by
    change ¬4≤b.al
    exact_mod_cast (show ¬(4:ℝ)≤(b.al:ℝ) by linarith only [al,ua])
  dsimp only [drift,profile];push_cast
  refine ⟨le_trans (by positivity) ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  apply max_le
  · apply max_le
    · nlinarith only [mul_le_mul al hμ (by norm_num) ap.le]
    · have h := mul_le_mul_of_nonneg_left (show (b.kl:ℝ)-1≤μ by linarith only [kl,km]) b0.le
      nlinarith only [h,mul_le_mul_of_nonneg_right al mp]
  · apply max_le
    · apply (div_le_iff₀ ang).mpr
      have ac : 2/a≤2/(b.al:ℝ) := div_le_div_of_nonneg_left (by norm_num) b0 al
      have alc : 2+2/a≤(angular b:ℝ) := by dsimp only [angular];push_cast;linarith only [ac]
      nlinarith only [jmul,angle,mul_le_mul_of_nonneg_right alc (mul_nonneg ap.le mp)]
    · apply (div_le_iff₀ den).mpr
      have bound : 1+(b.jl:ℝ)*b.kl/2≤max (b.ku:ℝ) (1+(b.jl:ℝ)*b.kl/2) := le_max_right _ _
      simp only [outerSlope,if_neg small]
      push_cast
      nlinarith only [bound,mul_nonneg (mul_nonneg ap.le mp) den.le]

theorem physical_box {m : ℕ} (hm : 299≤m) {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ}
    (V : EndpointViolation z i a) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 3/2≤a) (hA : a≤9/4) (hμ : 1/100≤(mean (reciprocalFamily a ζ)).re)
    (low : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ))
    (cov : Covers ⟨3/2,9/4,3/8,6/5,0,1⟩) :
    let q := reciprocalFamily a ζ
    let s := secondMoment q
    let S := Real.sqrt ((m:ℝ)*a)
    let ρ := a/S
    let k := a*s
    let R := ρ*(∑j,(q j).re)
    ∃ b v, Valid b v ∧ Scaled q a (profile b) v S ρ k R ∧
      k≤(b.ku:ℝ) ∧
      a^2*s≤(b.au:ℝ)*b.ku ∧ a^3*s≤(b.au:ℝ)^2*b.ku := by
  intro q s S ρ k R
  let μ := (mean q).re
  let W := ∑j,‖q j‖^2
  let X := ∑j,(q j).re
  let J := ∑j,(q j).im^2
  let j := J/W
  have hm0 : 0<m := by omega
  have mp : 0<(m:ℝ) := by exact_mod_cast hm0
  have mm : 299≤(m:ℝ) := by exact_mod_cast hm
  have ap := V.radius_pos
  have sp : 0<S := Real.sqrt_pos.mpr (mul_pos mp ap)
  have ss : S^2=(m:ℝ)*a := Real.sq_sqrt (by positivity)
  have rp : 0<ρ := div_pos ap sp
  have rs : ρ*S=a := div_mul_cancel₀ _ sp.ne'
  have mrho : (m:ℝ)*ρ^2=a := by dsimp only [ρ];rw [div_pow,ss];field_simp
  have xm : X=(m:ℝ)*μ := by change X=(m:ℝ)*(X/(m:ℝ));field_simp
  have rr : ρ*R=a*μ := by dsimp only [R];change ρ*(ρ*X)=_; rw [xm];linear_combination μ*mrho
  have μ0 : 0<μ := by change 1/100≤μ at hμ;linarith only [hμ]
  have xn : 0≤X := by rw [xm];positivity
  have rn : 0≤R := mul_nonneg rp.le xn
  have hs : 0≤s := QuadraticTangZhang.secondMoment_nonneg _
  have kn : 0≤k := mul_nonneg ap.le hs
  have wm : W=(m:ℝ)*s := sum_sq_eq_card_mul_secondMoment hm0 q
  have kw : ρ^2*W=k := by rw [wm];dsimp only [k];linear_combination s*mrho
  obtain ⟨_,mass,_,ang,_,_,_⟩ := V.gaussian_reciprocal_moments hm0 ζ hζ
  change (m:ℝ)≤(1+a)^2*W at mass
  have wp : 0<W := pos_of_mul_pos_right (mp.trans_le mass) (sq_nonneg _)
  have jw : j*W=J := div_mul_cancel₀ _ wp.ne'
  have jn : 0≤j := div_nonneg (Finset.sum_nonneg fun _ _=>sq_nonneg _) wp.le
  have ju : j≤1 := by
    apply (div_le_one wp).mpr (Finset.sum_le_sum fun l _=>?_)
    rw [Complex.sq_norm,Complex.normSq_apply];nlinarith only [sq_nonneg (q l).re]
  obtain ⟨kmin,kmax,_⟩ := EndpointShape.moderate_annulus_mass hm0 V ζ hζ ha hA low
  obtain ⟨b,v,inc,valid⟩ := cov a k j ⟨by norm_num;exact ha,by norm_num;exact hA,
    by norm_num;exact kmin,by norm_num;exact kmax,by simpa using jn,by simpa using ju⟩
  obtain ⟨ba,au,kl,kU,jl,jU⟩ := inc
  have cert := valid
  obtain ⟨bL,_,_,k0,j0,rp0,it0,cR,cT,_⟩ := valid
  have bR : 3/2≤(b.al:ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ) |>.mpr bL)
  have bP : 0<(b.al:ℝ) := by linarith only [bR]
  have roP := Rat.cast_pos (K:=ℝ) |>.mpr rp0
  have tiP := Rat.cast_pos (K:=ℝ) |>.mpr it0
  have rq : ρ≤(v.rho:ℝ) := by
    have H := Rat.cast_le (K:=ℝ) |>.mpr cR
    push_cast at H
    have h2 : ρ^2≤(v.rho:ℝ)^2 := (mul_le_mul_iff_right₀ mp).mp (by
      nlinarith only [mrho,au,H,mul_le_mul_of_nonneg_right mm (sq_nonneg (v.rho:ℝ))])
    exact (sq_le_sq₀ rp.le roP.le).mp h2
  have iq : 1/S≤(v.time:ℝ) := by
    apply (div_le_iff₀ sp).mpr
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (mul_nonneg tiP.le sp.le)
    have H := Rat.cast_le (K:=ℝ) |>.mpr cT
    push_cast at H
    nlinarith only [H,mul_le_mul_of_nonneg_right (mul_le_mul mm ba bP.le mp.le) (sq_nonneg (v.time:ℝ)),
      congrArg (fun z:ℝ=>z*(v.time:ℝ)^2) ss]
  rw [Complex.re_sum] at ang
  change a*J≤2*(1+a)*X at ang
  have jk : (m:ℝ)*(j*k)=a*J := by
    calc _ = a*(j*((m:ℝ)*s)) := by dsimp only [k];ring
         _ = _ := by rw [←wm,jw]
  have ar : j*k≤(2+2/a)*(a*μ) := by
    apply (mul_le_mul_iff_right₀ mp).mp
    calc _ = a*J := jk
         _ ≤ 2*(1+a)*X := ang
         _ = _ := by rw [xm];field_simp;ring
  obtain ⟨dn,da⟩ := drift_lower b ⟨ba,au,kl,kU,jl,jU⟩ bR hA
    (by exact_mod_cast k0) (by exact_mod_cast j0) hμ (EndpointShape.drift_mass hm0 V ζ hζ) ar
  have d0 : 0≤(rate (profile b) v:ℝ) := by dsimp only [rate];push_cast;positivity
  have dR : (rate (profile b) v:ℝ)≤R := by
    dsimp only [rate];push_cast
    rw [div_le_iff₀ roP]
    nlinarith only [da,rr,mul_le_mul_of_nonneg_right rq rn]
  have jc : 2*J≤(1-(curve b:ℝ))*W := by
    dsimp only [curve];push_cast
    nlinarith only [jw,mul_le_mul_of_nonneg_right jU wp.le]
  have capD : a^2*s≤(b.au:ℝ)*b.ku := by
    change a*s≤(b.ku:ℝ) at kU
    nlinarith only [mul_le_mul au kU (mul_nonneg ap.le hs) (ap.le.trans au)]
  have capA : a^3*s≤(b.au:ℝ)^2*b.ku := by
    nlinarith only [mul_le_mul au capD (mul_nonneg (sq_nonneg a) hs) (ap.le.trans au)]
  exact ⟨b,v,cert,⟨sp,ss,rp,rs,kw,rfl,wp,rq,iq,kl,(by dsimp only [profile];push_cast;exact kU.trans (le_max_left _ _)),by exact_mod_cast k0,d0,dR,jc⟩,kU,capD,capA⟩


end Borcea.MidPade

