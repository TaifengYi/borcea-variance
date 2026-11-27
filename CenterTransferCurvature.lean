import Borcea.MomentTransfer
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace Borcea.Manuscript
open Filter Set
open scoped Topology

private noncomputable def A (r t : ℝ) := ((1+t)^r+(1-t)^r)/2
private noncomputable def B (r t : ℝ) := r*((1+t)^(r-1)-(1-t)^(r-1))/2
private noncomputable def pairLogAux (p q e t : ℝ) :=
  (1-e/p)*(Real.log (1+t)+Real.log (1-t)) +
  Real.log (A (e-1) t) + e/q*Real.log (A (q/p) t)

noncomputable def pairLog (e : ℝ) := pairLogAux (17/10) (17/7) e

private noncomputable def slope (p q e t : ℝ) :=
  (1-e/p)*(1/(1+t)-1/(1-t)) +
  B (e-1) t / A (e-1) t + e/q*(B (q/p) t / A (q/p) t)

private theorem pairDiff (r t : ℝ) (hp : 0<1+t) (hm : 0<1-t) :
    HasDerivAt (A r) (B r t) t := by
  have p := ((hasDerivAt_id t).const_add 1).rpow_const (p:=r) (Or.inl hp.ne')
  have m := ((hasDerivAt_id t).const_sub 1).rpow_const (p:=r) (Or.inl hm.ne')
  convert (p.add m).div_const 2 using 1 <;> first | rfl | dsimp [A,B];ring

private theorem pairSecond (r : ℝ) : HasDerivAt (B r) (r*(r-1)) 0 := by
  have p := ((hasDerivAt_id (0:ℝ)).const_add 1).rpow_const (p:=r-1) (Or.inl (by norm_num))
  have m := ((hasDerivAt_id (0:ℝ)).const_sub 1).rpow_const (p:=r-1) (Or.inl (by norm_num))
  convert ((p.sub m).const_mul r).div_const 2 using 1 <;> first | rfl | norm_num [B];ring

private theorem logDiff (p q e t : ℝ) (hp : 0<1+t) (hm : 0<1-t) :
    HasDerivAt (pairLogAux p q e) (slope p q e t) t := by
  have plus := ((hasDerivAt_id t).const_add 1).log hp.ne'
  have m := ((hasDerivAt_id t).const_sub 1).log hm.ne'
  have pos r : 0<A r t := div_pos (add_pos (Real.rpow_pos_of_pos hp _) (Real.rpow_pos_of_pos hm _)) (by norm_num)
  have h r := (pairDiff r t hp hm).log (pos r).ne'
  convert (((plus.add m).const_mul (1-e/p)).add (h (e-1))).add
    ((h (q/p)).const_mul (e/q)) using 1 <;> first | rfl | dsimp [slope];ring

private theorem pairLogAux_second (p q e : ℝ) :
    deriv (deriv (pairLogAux p q e)) 0 =
      -2*(1-e/p) + (e-1)*(e-2) + (e/q)*(q/p)*(q/p-1) := by
  have ev : deriv (pairLogAux p q e) =ᶠ[𝓝 0] slope p q e := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1:ℝ)<0) (by norm_num : (0:ℝ)<1)] with t ht
    exact (logDiff p q e t (by linarith only [ht.1]) (by linarith only [ht.2])).deriv
  rw [ev.deriv_eq]
  have h r : HasDerivAt (fun t=>B r t/A r t) (r*(r-1)) 0 := by
    have v := (pairSecond r).div (pairDiff r 0 (by norm_num) (by norm_num)) (by norm_num [A])
    convert v using 1 <;> first | rfl | norm_num [A,B]
  have plus : HasDerivAt (fun t:ℝ=>1+t) 1 0 := (hasDerivAt_id (0:ℝ)).const_add 1
  have minus : HasDerivAt (fun t:ℝ=>1-t) (-1) 0 := (hasDerivAt_id (0:ℝ)).const_sub 1
  have constant : HasDerivAt (fun _:ℝ=>(1:ℝ)) 0 0 := hasDerivAt_const 0 1
  have ip : HasDerivAt (fun t:ℝ=>1/(1+t)) (-1) 0 := by
    have b := constant.div plus (by norm_num)
    norm_num at b
    exact b
  have im : HasDerivAt (fun t:ℝ=>1/(1-t)) 1 0 := by
    have b := constant.div minus (by norm_num)
    norm_num at b
    exact b
  have base : HasDerivAt (fun t:ℝ=>1/(1+t)-1/(1-t)) (-2) 0 := by
    rw [show (-2:ℝ) = (-1)-1 by norm_num]
    exact ip.sub im
  have result := (((base.const_mul (1-e/p)).add (h (e-1))).add
    ((h (q/p)).const_mul (e/q))).deriv
  convert result using 1 <;> first | rfl | ring

/-- Curvature at equal weights for the transfer from the 17/10 moment. -/
theorem pairLog_second (e : ℝ) : deriv (deriv (pairLog e)) 0 = e*(e-11/7) := by
  unfold pairLog
  rw [pairLogAux_second]
  ring

private theorem log_pair_sites (r t : ℝ) (hp : 0<1+t) (hm : 0<1-t) :
    Real.log (((1+t)/2)^r+((1-t)/2)^r) = (1-r)*Real.log 2 + Real.log (A r t) := by
  have powpos : 0<(1+t)^r+(1-t)^r := add_pos (Real.rpow_pos_of_pos hp _) (Real.rpow_pos_of_pos hm _)
  rw [Real.div_rpow hp.le (by norm_num : (0:ℝ)≤2),Real.div_rpow hm.le (by norm_num : (0:ℝ)≤2),
    ← add_div,Real.log_div powpos.ne' (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _).ne',
    Real.log_rpow (by norm_num : (0:ℝ)<2)]
  unfold A
  rw [Real.log_div powpos.ne' (by norm_num : (2:ℝ)≠0)]
  ring

/-- For any Hölder exponent p>1 the exact two-site coefficient has logarithmic
curvature e(e-(3p-4)/(p-1)) at equal weights. -/
theorem transfer_coefficient_curvature_general (p e : ℝ) (hp : 1 < p) :
    deriv (deriv (fun t:ℝ=>Real.log (MomentCertificate.momentCoefficientAt
      p (p/(p-1)) e ((1+t)/2) ((1-t)/2)))) 0 = e*(e-(3*p-4)/(p-1)) := by
  let q := p/(p-1)
  have p_ne : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have pm_ne : p-1 ≠ 0 := (sub_pos.mpr hp).ne'
  have constants : -2*(1-e/p) + (1-(e-1)) + (e/q)*(1-q/p) = 0 := by
    dsimp [q]
    field_simp [p_ne, pm_ne]
    ring
  have eq : (fun t:ℝ=>Real.log (MomentCertificate.momentCoefficientAt
      p q e ((1+t)/2) ((1-t)/2))) =ᶠ[𝓝 0] pairLogAux p q e := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1:ℝ)<0) (by norm_num : (0:ℝ)<1)] with t ht
    have hp : 0<1+t := by linarith only [ht.1]
    have hm : 0<1-t := by linarith only [ht.2]
    have xp : 0<(1+t)/2 := by positivity
    have yp : 0<(1-t)/2 := by positivity
    have zpos (r:ℝ) : 0<((1+t)/2)^r+((1-t)/2)^r :=
      add_pos (Real.rpow_pos_of_pos xp _) (Real.rpow_pos_of_pos yp _)
    unfold MomentCertificate.momentCoefficientAt pairLogAux
    rw [Real.log_mul (mul_pos (Real.rpow_pos_of_pos (mul_pos xp yp) _) (zpos _)).ne'
        (Real.rpow_pos_of_pos (zpos _) _).ne',
      Real.log_mul (Real.rpow_pos_of_pos (mul_pos xp yp) _).ne' (zpos _).ne',
      Real.log_rpow (mul_pos xp yp), Real.log_rpow (zpos _), Real.log_mul xp.ne' yp.ne',
      Real.log_div hp.ne' (by norm_num : (2:ℝ)≠0), Real.log_div hm.ne' (by norm_num : (2:ℝ)≠0),
      log_pair_sites _ _ hp hm, log_pair_sites _ _ hp hm]
    linear_combination constants * Real.log 2
  refine eq.deriv.deriv_eq.trans ((pairLogAux_second p q e).trans ?_)
  dsimp [q]
  field_simp [p_ne, pm_ne]
  ring

theorem transfer_coefficient_curvature (e : ℝ) :
    deriv (deriv (fun t:ℝ=>Real.log (MomentCertificate.momentCoefficientAt
      (17/10) (17/7) e ((1+t)/2) ((1-t)/2)))) 0 = e*(e-11/7) := by
  convert transfer_coefficient_curvature_general (17/10) e (by norm_num) using 1 <;> norm_num

end Borcea.Manuscript
#print axioms Borcea.Manuscript.transfer_coefficient_curvature_general
#print axioms Borcea.Manuscript.transfer_coefficient_curvature
