import Borcea.OrdinaryGamma

namespace Borcea.LowDegreeCover

open BorceaVariance FiniteCells FiniteExclusions

/-- Uniform ordinary displacement lower bound for the normalized families.
The exact disk-polarization estimate implies the rational bound used in the
ordinary Hermite correction. -/
theorem Configuration.offset_lower_seven {m : ℕ} (hn : 7≤m+1) (w : Configuration m)
    (j : Fin m) : 6/((m:ℝ)+1)≤‖w.offset j‖ := by
  have far (t : ℂ) (e : (rootPoly w.z).derivative.eval t=0) : 1≤dist (w.z w.mark) t := by
    have nd : (rootPoly w.z).derivative ≠ 0 := by intro h; exact w.simple (by simp [h])
    have mem := (Polynomial.mem_roots nd).mpr e
    rw [← w.enumeration] at mem
    obtain ⟨u,hu⟩ := List.mem_ofFn.mp (show t∈List.ofFn w.critical from mem)
    simpa only [← hu,w.atMark,dist_eq_norm] using (w.far u).le
  have h := six_div_lt_marked_pair hn w.z w.mark (w.mark.succAbove j) (Fin.succAbove_ne _ _) far
  simpa only [Configuration.offset,← w.atMark,dist_eq_norm,Nat.cast_add,Nat.cast_one] using h.le

/-- The ordinary part of rule 17, valid for every degree from seven. An
independent critical-product estimate multiplies directly into this inequality. -/
theorem Configuration.gamma_box {m : ℕ} (hn : 7≤m+1) (w : Configuration m)
    (hz : ∑j,w.z j=0) (c : Cell) (hw : w.inCell c) {Ulow U Y C s g : ℝ}
    (hLow : 0≤Ulow) (hL : Ulow≤w.energy) (hU : w.energy≤U)
    (al : (0:ℝ)≤c.a.lo) (rl : (0:ℝ)≤c.r.lo)
    (hY : ((m:ℝ)+1)/m*(U+(c.a.hi:ℝ)^2)≤Y)
    (hC : (((m:ℝ)+1)/m^2)*((m:ℝ)*U-(c.a.lo:ℝ)^2)≤C) (cPos : 0<C)
    (hs : -1≤s) (hl : (1+s)*Y≤(6/((m:ℝ)+1))^2) (hg : 0≤g)
    (hgap : g≤max 0 (max ((c.a.lo:ℝ)-(U+(c.a.hi:ℝ)^2)*(c.r.hi:ℝ)/2)
      ((Ulow+(c.a.lo:ℝ)^2)*(c.r.lo:ℝ)/2-(c.a.hi:ℝ)))) :
    (∏j,‖w.offset j‖^2)*(1+(m:ℝ)*hermiteCoeff s*((((m:ℝ)+1)/m*g)^2/C))≤Y^m := by
  have hm : 0<m := by omega
  have mp : 0<(m:ℝ) := by exact_mod_cast hm
  let K := ((m:ℝ)+1)/m
  let A := K*w.a
  let B := K*(w.energy+w.a^2)
  have kPos : 0<K := by dsimp [K]; positivity
  obtain ⟨hA,hB⟩ := w.offset_moments hm hz
  change mean w.offset=(A:ℂ) at hA
  change secondMoment w.offset=B at hB
  obtain ⟨hne,hMean,_⟩ := w.offset_product hm
  have sum := sum_sq_eq_card_mul_secondMoment hm w.offset
  rw [hB] at sum
  have hBpos : 0<B := by
    have hp := (sq_pos_of_pos (norm_pos_iff.mpr (hne ⟨0,hm⟩))).trans_le
      (Finset.single_le_sum (s:=Finset.univ) (fun j _ => sq_nonneg ‖w.offset j‖) (Finset.mem_univ _))
    rw [sum] at hp
    exact pos_of_mul_pos_right hp mp.le
  have aa := pow_le_pow_left₀ w.nonneg hw.1.2 2
  have aa' := pow_le_pow_left₀ al hw.1.1 2
  have bBound : B≤Y := (mul_le_mul_of_nonneg_left (add_le_add hU aa) kPos.le).trans hY
  have variance : B-A^2≤C := by
    have identity : B-A^2=(((m:ℝ)+1)/m^2)*((m:ℝ)*w.energy-w.a^2) := by
      dsimp [A,B,K]; field_simp [mp.ne']; ring
    rw [identity]
    apply le_trans _ hC
    exact mul_le_mul_of_nonneg_left (sub_le_sub (mul_le_mul_of_nonneg_left hU mp.le) aa') (by positivity)
  apply ordinary_gamma_bound hm w.offset hne hA hB hBpos bBound variance cPos hs
    (fun j => hl.trans (pow_le_pow_left₀ (by positivity) (w.offset_lower_seven hn j) 2))
    (mul_nonneg kPos.le hg)
  rw [hMean]
  let r := ‖mean w.q‖
  have aNonneg : 0 ≤ A := mul_nonneg kPos.le w.nonneg
  have normA : ‖(A:ℂ)‖=A := by simp [aNonneg]
  have normB : ‖(B:ℂ)*(mean w.q/2)‖=B*r/2 := by
    simp [norm_mul,norm_div,Real.norm_of_nonneg hBpos.le,r]; ring
  have left := norm_sub_norm_le (A:ℂ) ((B:ℂ)*(mean w.q/2))
  have right := norm_sub_norm_le ((B:ℂ)*(mean w.q/2)) (A:ℂ)
  rw [normA,normB] at left
  rw [normA,normB,norm_sub_rev] at right
  have near := mul_le_mul (add_le_add hU aa) hw.2.1.2 (norm_nonneg _) (by
    linarith only [hLow,hL,hU,sq_nonneg (c.a.hi:ℝ)])
  have far := mul_le_mul (add_le_add hL aa') hw.2.1.1 rl (by linarith only [hLow,hL,sq_nonneg w.a])
  have n1 := mul_le_mul_of_nonneg_left near kPos.le
  have n2 := mul_le_mul_of_nonneg_left far kPos.le
  have m1 := mul_le_mul_of_nonneg_left hw.1.1 kPos.le
  have m2 := mul_le_mul_of_nonneg_left hw.1.2 kPos.le
  apply (mul_le_mul_of_nonneg_left hgap kPos.le).trans
  rw [mul_max_of_nonneg _ _ kPos.le,mul_zero,max_le_iff,mul_max_of_nonneg _ _ kPos.le,max_le_iff]
  refine ⟨norm_nonneg _,?_,?_⟩ <;> dsimp only [A,B,r] at left right <;>
    linarith only [left,right,n1,n2,m1,m2]

end Borcea.LowDegreeCover
