import Borcea.LowDegreeCoverPhysical
import Borcea.SharpMarkSeparation
import Borcea.SeventeenTenths

namespace Borcea.LowDegreeCover

open BorceaVariance FiniteExclusions FiniteCells

/-- The two radii bounding the ordinary-root support tables in degrees
five through forty-three. The first two use the common lower bound 1. -/
theorem Configuration.ordinary_domain_of_le_43 {m : ℕ} (hm : 4≤m) (hm' : m+1≤43)
    (w : Configuration m) (hz : ∑j,w.z j=0) (c : ℂ)
    (hc : ∑j,‖w.z j-c‖^(17/10:ℝ)≤(m+1:ℕ)) (j : Fin m) :
    let y := ‖(w.a:ℂ)-w.z (w.mark.succAbove j)‖
    (if m+1≤6 then 1 else 6/((m:ℝ)+1))≤y ∧ y≤45 := by
  intro y
  let i := w.mark
  let k := w.mark.succAbove j
  have hk : k≠i := Fin.succAbove_ne _ _
  have hf (t : ℂ) (h : (rootPoly w.z).derivative.eval t=0) : 1≤dist (w.z i) t := by
    have nd : (rootPoly w.z).derivative ≠ 0 := by intro e; exact w.simple (by simp [e])
    have he := (Polynomial.mem_roots nd).mpr h
    rw [← w.enumeration] at he
    have : t∈List.ofFn w.critical := he
    obtain ⟨v,hv⟩ := List.mem_ofFn.mp this
    rw [← hv]
    simpa only [i,w.atMark,dist_eq_norm] using (w.far v).le
  have near : dist (w.z i) (w.z k)=y := by simp only [i,k,w.atMark,dist_eq_norm,y]
  constructor
  · split
    next h =>
      have low := sharp_marked_pair_separation (by omega : 2≤m+1) w.z i k hk hf
      rw [near] at low
      have h6 : ((m+1:ℕ):ℝ)≤6 := by exact_mod_cast h
      have h2 : (2:ℝ)≤((m+1:ℕ):ℝ) := by exact_mod_cast (show 2≤m+1 by omega)
      have sin := Real.sin_le_sin_of_le_of_le_pi_div_two
        (show -(Real.pi/2)≤Real.pi/6 by linarith [Real.pi_pos])
        (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h2)
        (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) h6)
      rw [Real.sin_pi_div_six] at sin
      linarith
    next h =>
      have dist := six_div_lt_marked_pair (by omega : 7≤m+1) w.z i k hk hf
      simpa only [near,Nat.cast_add,Nat.cast_one] using dist.le
  · let t : ℝ := 11/7
    have budget := MomentCertificate.seventeenTenths_sharpBudget w.z c hz hc
    have pair : ‖w.z i‖^t+‖w.z k‖^t ≤ (m+1:ℕ) := by
      have hsingle := Finset.single_le_sum (s:=Finset.univ.erase i)
        (fun j _ => Real.rpow_nonneg (norm_nonneg (w.z j)) t) (Finset.mem_erase.mpr ⟨hk,Finset.mem_univ k⟩)
      have hsum := Finset.sum_erase_add Finset.univ (fun j => ‖w.z j‖^t) (Finset.mem_univ i)
      linarith only [hsingle,hsum,show (∑j,‖w.z j‖^t)≤(m+1:ℕ) from budget]
    have atom (x : ℂ) : ‖x‖≤1+‖x‖^t := by
      rcases le_total ‖x‖ 1 with h | h
      · linarith only [h,Real.rpow_nonneg (norm_nonneg x) t]
      · have up := Real.rpow_le_rpow_of_exponent_le h (show (1:ℝ)≤t by norm_num [t])
        rw [Real.rpow_one] at up
        linarith
    rw [← near,dist_eq_norm]
    have hn43 : ((m+1:ℕ):ℝ)≤43 := by exact_mod_cast hm'
    exact (norm_sub_le _ _).trans (by linarith only [atom (w.z i),atom (w.z k),pair,hn43])

theorem Configuration.ordinary_domain {m : ℕ} (hm : 4≤m) (hm' : m+1≤23)
    (w : Configuration m) (hz : ∑j,w.z j=0) (c : ℂ)
    (hc : ∑j,‖w.z j-c‖^(17/10:ℝ)≤(m+1:ℕ)) (j : Fin m) :
    let y := ‖(w.a:ℂ)-w.z (w.mark.succAbove j)‖
    (if m+1≤6 then 1 else 6/((m:ℝ)+1))≤y ∧ y≤45 :=
  w.ordinary_domain_of_le_43 hm (by omega) hz c hc j

end Borcea.LowDegreeCover
