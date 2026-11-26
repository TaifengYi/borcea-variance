import Borcea.SeventeenFineLogDual
import Borcea.Sextic1710OrdinaryRay

namespace Borcea.FiniteExclusions.InverseLog
open BorceaVariance

/-- A tangent to log y+k/y supports the whole half-line y≥D as soon as it
supports the left endpoint. Its derivative crosses the derivative of the
tangent only at d and k*d/(d-k). -/
theorem positive_inv_tangent {D d k y : ℝ} (hD : 0<D) (hd : 0<d) (hk : 0≤k)
    (hkd : 2*k≤d) (hy : D≤y)
    (endpt : Real.log D+k/D ≤ Real.log d+k/d+(1/d-k/d^2)*(D-d)) :
    Real.log y+k/y ≤ Real.log d+k/d+(1/d-k/d^2)*(y-d) := by
  let f x := Real.log x+k/x-(1/d-k/d^2)*(x-d)
  let deriv x := (d-x)*((d-k)*x-k*d)/(d^2*x^2)
  have hd' : 0<d-k := by linarith
  have diff (x : ℝ) (hx : 0<x) : HasDerivAt f (deriv x) x := by
    have h1 := (Real.hasDerivAt_log hx.ne').add ((hasDerivAt_const x k).div (hasDerivAt_id x) hx.ne')
    have h2 := ((hasDerivAt_id x).sub_const d).const_mul (1/d-k/d^2)
    convert h1.sub h2 using 1 <;> first | rfl | (dsimp [deriv]; field_simp [hx.ne',hd.ne']; ring)
  have compare {l u : ℝ} (hl : 0<l) (hlu : l≤u) (up : Bool)
      (sgn : ∀ x : ℝ, l≤x → x≤u → if up then 0≤deriv x else deriv x≤0) :
      if up then f l≤f u else f u≤f l := by
    have hc : ContinuousOn f (Set.Icc l u) := fun x hx => (diff x (hl.trans_le hx.1)).continuousAt.continuousWithinAt
    have df (x : ℝ) (hx : x∈interior (Set.Icc l u)) := (diff x (hl.trans_le (interior_subset hx).1)).hasDerivWithinAt (s:=interior (Set.Icc l u))
    cases up
    · apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc l u) hc df
        (fun x hx => sgn x (interior_subset hx).1 (interior_subset hx).2)
        (Set.left_mem_Icc.mpr hlu) (Set.right_mem_Icc.mpr hlu) hlu
    · apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc l u) hc df
        (fun x hx => sgn x (interior_subset hx).1 (interior_subset hx).2)
        (Set.left_mem_Icc.mpr hlu) (Set.right_mem_Icc.mpr hlu) hlu
  have hy' := hD.trans_le hy
  have bound : f y≤f d := by
    by_cases dy : d≤y
    · apply compare hd dy false
      intro x dx _
      apply div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr dx) _) (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left dx hd'.le, mul_nonneg hd.le (sub_nonneg.mpr hkd)]
    · by_cases lo : k*d≤(d-k)*y
      · apply compare hy' (le_of_not_ge dy) true
        intro x yx xd
        exact div_nonneg (mul_nonneg (sub_nonneg.mpr xd)
          (sub_nonneg.mpr (lo.trans (mul_le_mul_of_nonneg_left yx hd'.le)))) (by positivity)
      · have low : f y≤f D := by
          apply compare hD hy false
          intro x _ xy
          exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
            (sub_nonneg.mpr (xy.trans (le_of_not_ge dy)))
            (sub_nonpos.mpr ((mul_le_mul_of_nonneg_left xy hd'.le).trans (le_of_not_ge lo)))) (by positivity)
        apply low.trans
        dsimp [f]; linarith
  dsimp [f] at bound
  linarith

/-- The opposite-ray logarithm has a global tangent without an endpoint test. -/
theorem negative_inv_tangent {d k y : ℝ} (hd : 0<d) (hk : 0≤k) (hy : 0<y) :
    Real.log y-k/y ≤ Real.log d-k/d+(1/d+k/d^2)*(y-d) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hd)
  rw [Real.log_div hy.ne' hd.ne'] at h
  have p : 0≤k*(y-d)^2/(y*d^2) := by positivity
  have e : k/y-k/d+k/d^2*(y-d)=k*(y-d)^2/(y*d^2) := by field_simp; ring
  rw [← e] at p
  linarith [show 1/d*(y-d) = y/d-1 by field_simp]

private theorem power_tangent {x h : ℝ} (hx : 0≤x) (hh : 0<h) :
    (11/7:ℝ)*h^4*x-(4/7:ℝ)*h^11 ≤ x^(11/7:ℝ) := by
  have h7 := pow_pos hh 7
  have v := one_add_mul_self_le_rpow_one_add (s := x/h^7-1)
    (by linarith [div_nonneg hx h7.le]) (by norm_num : (1:ℝ)≤11/7)
  rw [show 1+(x/h^7-1)=x/h^7 by ring,Real.div_rpow hx h7.le] at v
  have e : (h^7)^(11/7:ℝ)=h^11 := by rw [← Real.rpow_natCast_mul hh.le]; norm_num
  rw [e,le_div_iff₀ (pow_pos hh 11)] at v
  exact (show _ = (1+11/7*(x/h^7-1))*h^11 by field_simp [hh.ne']; ring).trans_le v

private theorem ray_bound {a sg y c L k w d h C : ℝ} (hs : sg^2=1)
    (hL : 0≤L) (hh : 0<h) (slope : |c-sg*w|≤L*(11/7)*h^4)
    (ray : Real.log y-sg*k/y ≤ Real.log d-sg*k/d+w*(y-d))
    (upper : Real.log d-sg*k/d-w*d+sg*w*a+(4/7)*L*h^11≤C) :
    Real.log y-k*(sg/y)+c*(a-sg*y)-L*|sg*y-a|^(11/7:ℝ)≤C := by
  have pt := mul_le_mul_of_nonneg_left (power_tangent (abs_nonneg (a-sg*y)) hh) hL
  have ab := (le_abs_self ((c-sg*w)*(a-sg*y))).trans_eq (abs_mul _ _)
  have v := ab.trans (mul_le_mul_of_nonneg_right slope (abs_nonneg _))
  rw [abs_sub_comm (sg*y) a]
  have e : (c-sg*w)*(a-sg*y)=c*(a-sg*y)-sg*w*a+w*y := by
    linear_combination w*y*hs
  rw [e] at v
  rw [show k*(sg/y)=sg*k/y by ring]
  linarith only [pt,v,ray,upper]

noncomputable def posSlope (d k : ℝ) := 1/d+k/d^2
noncomputable def negSlope (d k : ℝ) := 1/d-k/d^2

/-- A pair of tangents and a single left-endpoint check certify the
ordinary-root first reciprocal trace dual on an entire annulus. -/
theorem ordinary_point {D a A B c k L dp dn hp hn C : ℝ} (z : ℂ)
    (hD : 0<D) (hy : D≤‖(a:ℂ)-z‖) (lo : A≤a) (hi : a≤B) (hk : 0≤k) (hL : 0≤L)
    (dp0 : 0<dp) (dn0 : 0<dn) (hp0 : 0<hp) (hn0 : 0<hn) (dk : 2*k≤dn)
    (endpt : Real.log D+k/D≤Real.log dn+k/dn+negSlope dn k*(D-dn))
    (p : |c-posSlope dp k|≤L*(11/7)*hp^4) (v : |c+negSlope dn k|≤L*(11/7)*hn^4)
    (cp : Real.log dp-k/dp-posSlope dp k*dp+posSlope dp k*B+(4/7)*L*hp^11≤C)
    (cn : Real.log dn+k/dn-negSlope dn k*dn-negSlope dn k*A+(4/7)*L*hn^11≤C) :
    Real.log ‖(a:ℂ)-z‖-k*((a:ℂ)-z)⁻¹.re+c*z.re-L*‖z‖^(11/7:ℝ)≤C := by
  let y := ‖(a:ℂ)-z‖
  have y0 : 0<y := hD.trans_le hy
  have wp : 0≤posSlope dp k := by dsimp [posSlope]; positivity
  have wn : 0≤negSlope dn k := by
    have d' : 0<dn^2 := sq_pos_of_pos dn0
    dsimp [negSlope]; apply sub_nonneg.mpr
    rw [div_le_div_iff₀ d' dn0]
    nlinarith [mul_nonneg dn0.le (show 0≤dn-k by linarith)]
  apply OrdinaryRays.support_of_rays (by norm_num) (by norm_num) hL z (norm_pos_iff.mp y0)
  intro sg sgpm
  rcases sgpm with rfl|rfl
  · apply ray_bound (d:=dp) (h:=hp) (w:=posSlope dp k) (by norm_num) hL hp0
    · simpa using p
    · simpa only [one_mul,posSlope,y] using negative_inv_tangent dp0 hk y0
    · simpa only [one_mul] using ((show Real.log dp-k/dp-posSlope dp k*dp+posSlope dp k*a+
          (4/7)*L*hp^11≤C by linarith only [cp,mul_le_mul_of_nonneg_left hi wp]))
  · apply ray_bound (d:=dn) (h:=hn) (w:=negSlope dn k) (by norm_num) hL hn0
    · simpa using v
    · simpa only [neg_one_mul,neg_div,sub_neg_eq_add,negSlope] using positive_inv_tangent hD dn0 hk dk hy endpt
    · simp only [neg_one_mul,neg_div,sub_neg_eq_add,neg_mul,one_mul]
      linarith only [cn,mul_le_mul_of_nonneg_left lo wn]

/-- Separation supplies a common lower radius for every ordinary root of
every polynomial in a finite range of degrees. -/
theorem physical {m : ℕ} (hm : 6≤m) (z : Fin (m+1)→ℂ) (i : Fin (m+1)) (a : ℝ)
    (ha : 0≤a) (hi : z i=(a:ℂ)) (hz : ∑j,z j=0) (c₀ : ℂ)
    (hcost : ∑j, ‖z j-c₀‖^(17/10:ℝ) ≤ (m+1:ℕ))
    (hd : (rootPoly z).derivative.eval (z i)≠0) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hf : ∀ w, (rootPoly z).derivative.eval w=0 → 1≤dist (z i) w)
    {D k c L C : ℝ} (hD : D≤6/((m:ℝ)+1)) (hk : 0≤k) (hL : 0≤L)
    (point : ∀ w : ℂ, D≤‖(a:ℂ)-w‖ →
      Real.log ‖(a:ℂ)-w‖-k*((a:ℂ)-w)⁻¹.re+c*w.re-L*‖w‖^(11/7:ℝ)≤C) :
    Real.log ((m:ℝ)+1)+∑j,Real.log ‖(a:ℂ)-ζ j‖ ≤ (m:ℝ)*C+c*a+
      k*(m:ℝ)*‖mean (reciprocalFamily a ζ)‖/2+L*((m:ℝ)+1-a^(11/7:ℝ)) := by
  have bound := ordinary_trace_log_support (by omega : 0<m) z i a ha hi hz hd ζ hζ
    (ℓ:=0) (C:=C) (d:=c) hk le_rfl hL (MomentCertificate.seventeenTenths_sharpBudget z c₀ hz hcost)
    (b:=(mean (reciprocalFamily a ζ)).re) le_rfl
  norm_num at bound
  apply bound
  intro j
  have sep := six_div_lt_marked_pair (by omega : 7≤m+1) z i (i.succAbove j) (Fin.succAbove_ne i j) hf
  rw [hi,dist_eq_norm,Nat.cast_add,Nat.cast_one] at sep
  have pt := point _ (hD.trans sep.le)
  simp only [Complex.inv_re,Complex.sub_re,Complex.ofReal_re] at pt
  linarith only [pt]

end Borcea.FiniteExclusions.InverseLog
