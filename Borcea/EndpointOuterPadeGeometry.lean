import Borcea.EndpointOuterPadeWeight
import Borcea.EndpointOuterAngularFloor

namespace Borcea.OuterPade
open BorceaVariance

theorem slope_le (b : Box) {a : ℝ} (ap : 0<a) (al : (b.al:ℝ)≤a) (a0 : 7/2≤(b.al:ℝ)) :
    (outerSlope b:ℝ)*a≤outerAngularCoefficient a := by
  have bp : 0<(b.al:ℝ) := by linarith only [a0]
  unfold outerSlope
  by_cases four : 4≤b.al
  · rw [if_pos four]
    have h4 : 4≤a := (by exact_mod_cast four : (4:ℝ)≤(b.al:ℝ)).trans al
    rw [outerAngularCoefficient,if_pos h4];push_cast
    apply (mul_le_mul_iff_right₀ bp).mp
    field_simp
    linarith only [al]
  · rw [if_neg four];push_cast
    unfold outerAngularCoefficient
    split_ifs <;> linarith

theorem drift_lower (b : Box) {a k μ j : ℝ} (inc : Inside b a k j)
    (ab : 7/2≤(b.al:ℝ)) (kb : 0≤(b.kl:ℝ)) (jb : 0≤(b.jl:ℝ))
    (hμ : 1/100≤μ) (km : k-1≤μ)
    (angle : j*k≤(2+2/a)*(a*μ))
    (outer : 1+outerAngularCoefficient a*j*(k/a)≤k+(2*a-1)*μ) :
    0≤(drift b:ℝ) ∧ (drift b:ℝ)≤a*μ := by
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
  have sl : 0≤(outerSlope b:ℝ) := by
    unfold outerSlope;split_ifs <;> push_cast
    · apply sub_nonneg.mpr ((div_le_one b0).mpr (by linarith only [ab]))
    · norm_num
  have jmul := mul_le_mul jl kl kb jn
  have up := slope_le b ap al ab
  have term : (outerSlope b:ℝ)*b.jl*b.kl≤outerAngularCoefficient a*j*(k/a) := by
    have h1 := mul_le_mul_of_nonneg_left jmul sl
    have h2 := mul_le_mul_of_nonneg_right up (mul_nonneg jn kn)
    apply (mul_le_mul_iff_right₀ ap).mp
    have eq : outerAngularCoefficient a*j*(k/a)*a=outerAngularCoefficient a*j*k := by field_simp
    nlinarith only [eq,mul_le_mul_of_nonneg_right h1 ap.le,h2]
  have dBound : (2*a-1)*μ≤(2-1/(b.au:ℝ))*(a*μ) := by
    have h : a/(b.au:ℝ)≤1 := (div_le_one aU).mpr au
    have ep : (2-1/(b.au:ℝ))*(a*μ)=(2*a-a/(b.au:ℝ))*μ := by ring
    rw [ep]
    nlinarith only [mul_le_mul_of_nonneg_right h mp]
  dsimp only [drift];push_cast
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
      nlinarith only [term,outer,ku,dBound]

theorem sector_of_check (b : Box) (r0 : 0≤(drift b:ℝ)) (ok : AngleOK b) :
    let r := min 1 (drift b:ℝ)
    (3*(1-r)-4*Real.sqrt (r*(2-r)))/5≤(curve b:ℝ) := by
  intro r
  have rp : 0≤r := le_min zero_le_one r0
  have r1 : r≤1 := min_le_left _ _
  have prod : 0≤r*(2-r) := mul_nonneg rp (by linarith only [r1])
  rcases ok with low|sq
  · have H := Rat.cast_le (K:=ℝ) |>.mpr low
    push_cast at H
    change 3*(1-r)-5*(curve b:ℝ)≤0 at H
    linarith only [H,Real.sqrt_nonneg (r*(2-r))]
  · have H := Rat.cast_le (K:=ℝ) |>.mpr sq
    push_cast at H
    change (3*(1-r)-5*(curve b:ℝ))^2≤16*r*(2-r) at H
    have hs := Real.sq_sqrt prod
    have x : 3*(1-r)-5*(curve b:ℝ)≤4*Real.sqrt (r*(2-r)) := by
      by_contra! h
      have pn : 0≤4*Real.sqrt (r*(2-r)) := by positivity
      have bad := (sq_lt_sq₀ pn (pn.trans h.le)).mpr h
      nlinarith only [bad,H,hs]
    linarith only [x]

/-- The denominator of the Gaussian weight is a lower bound on the real
linear and quadratic phase measured in units of the square root of mass. -/
theorem normalized_den (b : Box) (v : Constants) (wf : WeightFits b v) {N S k R x t : ℝ}
    (N0 : 0<N) (Sp : 0<S) (tp : 0≤t) (nx : S*t=x) (sqrtN : S*Real.sqrt k=Real.sqrt N)
    (M Q : ℂ) (Mreal : S*R=M.re) (qreal : (curve b:ℝ)*N≤Q.re)
    (d0 : 0≤(rate b v:ℝ)) (dR : (rate b v:ℝ)≤R)
    (kL : (v.rootL:ℝ)≤Real.sqrt k) (kU : Real.sqrt k≤(v.rootU:ℝ))
    (l : ℚ) (ln : 0≤(l:ℝ)) (lx : (l:ℝ)≤x) :
    (den b v l:ℝ)*Real.sqrt N≤M.re+t*Q.re := by
  obtain ⟨cp,ru,rl,_,_⟩ := wf
  have sn := Real.sqrt_nonneg N
  have d : (rate b v:ℝ)/(v.rootU:ℝ)*Real.sqrt N≤M.re := by
    rw [←sqrtN,←Mreal]
    apply (mul_le_mul_iff_right₀ ru).mp
    have u := mul_le_mul dR kU (Real.sqrt_nonneg k) (d0.trans dR)
    have eq : (rate b v:ℝ)/(v.rootU:ℝ)*(S*Real.sqrt k)*(v.rootU:ℝ)=S*((rate b v:ℝ)*Real.sqrt k) := by
      field_simp
    nlinarith only [eq,mul_le_mul_of_nonneg_left u Sp.le]
  have y : (l:ℝ)*(curve b:ℝ)*(v.rootL:ℝ)*Real.sqrt N≤t*Q.re := by
    have h := mul_le_mul lx kL rl (ln.trans lx)
    have eq : x*Real.sqrt k*(curve b:ℝ)*Real.sqrt N=t*((curve b:ℝ)*N) := by
      rw [←nx]
      calc _ = t*(curve b:ℝ)*(S*Real.sqrt k)*Real.sqrt N := by ring
           _ = _ := by rw [sqrtN, mul_assoc (t*(curve b:ℝ)),Real.mul_self_sqrt N0.le];ring
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h cp.le) sn,eq,
      mul_le_mul_of_nonneg_left qreal tp]
  dsimp only [den];push_cast
  nlinarith only [d,y]

end Borcea.OuterPade
