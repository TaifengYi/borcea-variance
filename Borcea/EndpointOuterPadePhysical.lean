import Borcea.EndpointOuterPadeGeometry
import Borcea.EndpointOuterPadeMoments
import Borcea.EndpointOuterShapeSound

namespace Borcea.OuterPade
open BorceaVariance

theorem physical_box {m : ℕ} (hm : 299≤m) {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ}
    (V : EndpointViolation z i a) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 7/2≤a) (hA : a≤6) (hμ : 1/100≤(mean (reciprocalFamily a ζ)).re)
    {L U : ℚ} (cov : Covers ⟨L,U,0,2,0,1⟩) (hl : (L:ℝ)≤a) (hu : a≤(U:ℝ)) :
    let q := reciprocalFamily a ζ
    let s := secondMoment q
    let S := Real.sqrt ((m:ℝ)*a)
    let ρ := a/S
    let k := a*s
    let R := ρ*(∑j,(q j).re)
    ∃ b v, Valid b v ∧ Scaled q a b v S ρ k R ∧
      0≤(drift b:ℝ) ∧ (drift b:ℝ)≤a*(mean q).re ∧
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
  have far l : 1<‖(a:ℂ)-ζ l‖ := by
    have mem : ζ l∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    simpa only [V.mark_eq,dist_eq_norm] using V.outside _ (Polynomial.isRoot_of_mem_roots mem)
  have hEnd : factorMean q a 1≤1 := by
    simpa only [factorMean,Complex.ofReal_one,mul_one,div_le_one mp,q] using V.segment_factor_budget hm0 ζ hζ ap.le le_rfl
  have ku := FiniteExclusions.scaled_secondMoment_le_one_add_factor hm0 a ap.le ζ (fun l=>(far l).le) hEnd
  change k≤1+1 at ku
  obtain ⟨b,v,inc,valid⟩ := cov a k j ⟨hl,hu,by simpa using kn,by norm_num;linarith only [ku],
    by simpa using jn,by simpa using ju⟩
  obtain ⟨ba,au,kl,kU,jl,jU⟩ := inc
  have cert := valid
  obtain ⟨bL,_,_,k0,j0,rp0,it0,cR,cT,_⟩ := valid
  have bR : 7/2≤(b.al:ℝ) := by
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
  have og := V.outer_angular_floor hm0 ζ hζ (by linarith only [ha]) hA
  change (m:ℝ)+outerAngularCoefficient a*J≤a*W+(2*a-1)*X at og
  have out : 1+outerAngularCoefficient a*j*(k/a)≤k+(2*a-1)*μ := by
    apply (mul_le_mul_iff_right₀ mp).mp
    have ka : k/a=s := by dsimp only [k];field_simp
    rw [ka]
    calc _ = (m:ℝ)+outerAngularCoefficient a*J := by rw [←jw,wm];ring
         _ ≤ a*W+(2*a-1)*X := og
         _ = _ := by rw [wm,xm];dsimp only [k];ring
  obtain ⟨dn,da⟩ := drift_lower b ⟨ba,au,kl,kU,jl,jU⟩ bR
    (by exact_mod_cast k0) (by exact_mod_cast j0) hμ (EndpointShape.drift_mass hm0 V ζ hζ) ar out
  have d0 : 0≤(rate b v:ℝ) := by dsimp only [rate];push_cast;positivity
  have dR : (rate b v:ℝ)≤R := by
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
  exact ⟨b,v,cert,⟨sp,ss,rp,rs,kw,rfl,wp,rq,iq,kl,kU,by exact_mod_cast k0,d0,dR,jc⟩,dn,da,capD,capA⟩

end Borcea.OuterPade
