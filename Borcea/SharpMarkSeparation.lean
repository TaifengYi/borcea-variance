import Borcea.DiskPolarization
import Borcea.Separation
import Mathlib.RingTheory.SimpleRing.Principal

namespace Borcea

open Polynomial BorceaVariance

/-- The Grace–Walsh separation estimate for two ordinary roots when the unit
disk about the first root contains no critical point in its interior. -/
theorem sharp_marked_pair_separation {n : ℕ} (hn : 2≤n) (z : Fin n → ℂ)
    (i j : Fin n) (hji : j≠i)
    (hf : ∀ w, (rootPoly z).derivative.eval w=0 → 1≤dist (z i) w) :
    2*Real.sin (Real.pi/(n:ℝ)) ≤ dist (z i) (z j) := by
  classical
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  let Y := z i-z j
  have hreg : (rootPoly z).derivative.eval (z i)≠0 := by
    intro h; have he := hf _ h; rw [dist_self] at he; linarith
  have hj : j∈Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji,Finset.mem_univ _⟩
  have hY : Y≠0 := by
    intro h; apply hreg; rw [derivative_eval_mark]; exact Finset.prod_eq_zero hj h
  have hz : (markedPrimitive z i).eval Y=0 := by
    simp only [markedPrimitive,eval_prod,eval_sub,eval_one,eval_mul,eval_C,eval_X]
    apply Finset.prod_eq_zero hj
    change 1-Y⁻¹*Y=0
    rw [inv_mul_cancel₀ hY,sub_self]
  have hcard : (rootPoly z).derivative.roots.card = m := by
    rw [BorceaVariance.roots_card,Polynomial.natDegree_derivative]; simp [rootPoly]
  have he := multiset_fin_enumeration (rootPoly z).derivative.roots
  rw [hcard] at he
  obtain ⟨ζ,hζ⟩ := he
  let v (j : Fin m) := (z i-ζ j)⁻¹*Y
  have hv (j : Fin m) : ‖v j‖≤‖Y‖ := by
    have hmem : ζ j∈(rootPoly z).derivative.roots := by rw [← hζ]; simp
    have far := hf _ (Polynomial.isRoot_of_mem_roots hmem)
    dsimp [v]
    rw [norm_mul,norm_inv]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by simpa [dist_eq_norm] using far))
  obtain ⟨u,hu,heq⟩ := disk_integral_product_coincidence 1 v (norm_nonneg Y) hv
  have heval := hz.symm.trans (markedPrimitive_integral z i hreg Y)
  rw [← hζ] at heval
  simp only [Multiset.map_coe,List.map_ofFn,Multiset.prod_coe,List.prod_ofFn,Function.comp_def] at heval
  simp only [eval_one,one_mul] at heq
  have hzero : (equalMeanPrimitive (m+1) u).eval 1=0 := by
    rw [equalMeanPrimitive_integral (Nat.succ_ne_zero m),mul_one,Nat.succ_sub_one]
    simp_rw [mul_comm u]
    apply heq.trans
    convert heval.symm using 1
    apply intervalIntegral.integral_congr
    intro t _
    apply Finset.prod_congr rfl
    intro k _
    dsimp only [v]
    ring
  rw [equalMeanPrimitive_eval,mul_one] at hzero
  have hnC : ((m+1:ℕ):ℂ)≠0 := by exact_mod_cast (Nat.succ_ne_zero m)
  have hsum := (mul_eq_zero.mp hzero).resolve_left (inv_ne_zero hnC)
  let b := 1-u
  change ∑ k∈Finset.range (m+1), b^k=0 at hsum
  have hb : b≠1 := by
    intro h
    apply hnC
    simpa only [h,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] using hsum
  have hroot : b^(m+1)=1 := by
    have g := geom_sum_mul b (m+1)
    rw [hsum,zero_mul] at g
    exact sub_eq_zero.mp g.symm
  have sep := rootOfUnity_distance hn hroot hb
  have hd : ‖b-1‖=‖u‖ := by simp [b]
  simpa only [dist_eq_norm,Y] using (sep.trans_eq hd).trans hu

/-- Rational left endpoint used by the ordinary support registers in degrees
seven through ten. -/
theorem six_div_lt_marked_pair {n : ℕ} (hn : 7≤n) (z : Fin n → ℂ) (i j : Fin n)
    (hji : j≠i) (hf : ∀ w, (rootPoly z).derivative.eval w=0 → 1≤dist (z i) w) :
    6/(n:ℝ) < dist (z i) (z j) :=
  (six_div_lt_rootSeparation hn).trans_le (sharp_marked_pair_separation (by omega) z i j hji hf)

end Borcea
