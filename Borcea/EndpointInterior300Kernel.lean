import Borcea.EndpointInterior300Prices
import Borcea.EndpointMarkedChordDeleted

namespace Borcea.ScaledDrift.Interior300
open BorceaVariance

theorem round_up (x : ℚ) : x≤round x := by
  unfold round
  rw [le_div_iff₀ (by norm_num)]
  exact (mul_comm x 10000000).le.trans (Nat.le_ceil _)

private theorem price_of_exp {F W : ℝ} (hw : 0≤W) (cap : F≤W*3) (f s : ℚ)
    (hf : 0≤(f:ℝ)) (bound : F≤W*((f:ℝ)*Real.exp (-(s:ℝ)))) :
    F≤W*(priced f s:ℝ) := by
  unfold priced
  split_ifs with non
  · rw [Rat.cast_min,Rat.cast_ofNat,Rat.cast_mul,mul_min_of_nonneg _ _ hw]
    exact le_min cap (bound.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (SmallMassGrid.negExp_sound s non) hf) hw))
  · simpa only [Rat.cast_ofNat] using cap

theorem kernel_price_sound {m : ℕ} (hm : 0<m) (q : Fin m→ℂ) (hq : ∀j,‖q j‖≤1)
    (b : Box) {W X R a u : ℝ} (hp : 0<a) (hu : 0≤u) (hua : u≤a)
    (hW : ∑j,‖q j‖^2=W) (hR : ∑j,(q j).re=R) (hX : X^2=W)
    (br : 0<(b.root:ℝ)) (bx : (b.root:ℝ)≤X) (gl : 0≤(b.lo:ℝ)) (gR : (b.lo:ℝ)*X≤R)
    (hQ : (1-2*(b.imag:ℝ))*W≤∑j,(q j^2).re)
    (scale : 6*R≤a*W) (endBudget : (∑j,‖1-(a:ℂ)*q j‖)≤m) (seg : (∑j,‖1-(u:ℂ)*q j‖)≤m)
    (l h : ℚ) (hl : 0≤(l:ℝ)) (lx : (l:ℝ)≤u*X) (xh : u*X≤(h:ℝ)) :
    directMajorant q u 1≤W*(kernelPrice b l h:ℝ) := by
  let F := directMajorant q u 1
  let v := (h:ℝ)/b.root
  have xp := br.trans_le bx
  have wp : 0<W := hX ▸ sq_pos_of_pos xp
  have ru := (mul_nonneg gl xp.le).trans gR
  have uv : u≤v := (le_div_iff₀ br).mpr ((mul_le_mul_of_nonneg_left bx hu).trans xh)
  have vn := hu.trans uv
  have sq := pow_le_pow_left₀ hl lx 2
  have cap : F≤W*3 := by
    have wr : W=(m:ℝ)*secondMoment q := hW.symm.trans (sum_sq_eq_card_mul_secondMoment hm q)
    have fm : factorMean q u 1≤1 := by
      simpa only [factorMean,Complex.ofReal_one,mul_one,div_le_one (show 0<(m:ℝ) by exact_mod_cast hm)] using seg
    have d := deleted_mean_exp hm q u 1
    rw [←wr] at d
    have e := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) m) (sub_nonpos.mpr fm))
    exact d.trans (mul_le_mul_of_nonneg_left (by linarith only [e]) wp.le)
  have sr : 6*(∑j,(q j).re)≤a*(∑j,‖q j‖^2) := by rw [hW,hR];exact scale
  have rr : 0≤∑j,(q j).re := hR ▸ ru
  have t0 := div_nonneg hu hp.le
  have t1 := (div_le_one hp).mpr hua
  have prod := marked_chord_gaussian q hq hp.le t0 t1 endBudget rr sr
  have erased := marked_chord_deleted q hq hp.le t0 t1 endBudget rr sr
  have au : a*(u/a)=u := by field_simp
  dsimp only at prod erased
  rw [au,hW] at prod erased
  have shape : (l:ℝ)^2/(3*(1+v))≤u^2*W/(3*(1+u)) := by
    rw [←hX,←mul_pow]
    exact div_le_div₀ (sq_nonneg _) sq (by positivity) (by linarith only [uv])
  have shapeG := Real.exp_le_exp.mpr (neg_le_neg shape)
  rw [←neg_div] at shapeG
  unfold kernelPrice
  dsimp only
  rw [Rat.cast_min,mul_min_of_nonneg _ _ wp.le]
  apply le_min
  · split_ifs with smaller
    · have v1 : v<1 := by simpa only [Rat.cast_div,Rat.cast_one,v] using (Rat.cast_lt (K:=ℝ)).mpr smaller
      have p := middle_deleted_price_of_full q hq hu (uv.trans_lt v1) (mul_one u) hW prod
      have divBound : 1/(1-u)≤1/(1-v) := one_div_le_one_div_of_le (sub_pos.mpr v1) (by linarith only [uv])
      have scalar : F ≤ W*(min (9/2) (1/(1-v))*Real.exp (-((l:ℝ)^2/(3*(1+v))))) := by
        rw [min_mul_of_nonneg _ _ (Real.exp_nonneg _),mul_min_of_nonneg _ _ wp.le]
        refine le_min (erased.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left shapeG (by norm_num)) wp.le)) ?_
        rw [div_eq_mul_inv] at p
        apply p.trans (mul_le_mul_of_nonneg_left _ wp.le)
        calc
          _ = (1/(1-u))*Real.exp (-(u^2*W)/(3*(1+u))) := by ring
          _ ≤ _ := mul_le_mul divBound shapeG (Real.exp_pos _).le (by positivity [sub_pos.mpr v1])
      apply price_of_exp wp.le cap _ _ (by push_cast;exact le_min (by norm_num) (by positivity [sub_pos.mpr v1]))
      simpa only [Rat.cast_min,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_sub,Rat.cast_add,Rat.cast_pow,Rat.cast_mul,v] using scalar
    · apply price_of_exp wp.le cap _ _ (by norm_num)
      push_cast
      apply erased.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left _ (by norm_num)) wp.le)
      exact shapeG
  · split_ifs with small
    · have v9 : v<9/10 := by simpa only [Rat.cast_div,Rat.cast_ofNat,v] using (Rat.cast_lt (K:=ℝ)).mpr small
      have v1 : v<1 := by linarith
      have u1 := uv.trans_lt v1
      let C := 1/2-(b.imag:ℝ)-v*(1/3+v/(4*(1-v)))
      let E := (b.lo:ℝ)*l+min (C*(l:ℝ)^2) (C*(h:ℝ)^2)
      have frac : u/(4*(1-u))≤v/(4*(1-v)) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith only [uv]
      have cv := mul_le_mul uv (add_le_add_right frac (1/3)) (by positivity [sub_pos.mpr u1]) vn
      have qv : min (C*(l:ℝ)^2) (C*(h:ℝ)^2)≤C*(u*X)^2 := by
        rcases le_total 0 C with h|h
        · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left sq h)
        · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (mul_nonneg hu xp.le) xh 2) h)
      have lower : (b.lo:ℝ)*l≤R*u := (mul_le_mul_of_nonneg_left lx gl).trans
        (by nlinarith only [mul_le_mul_of_nonneg_right gR hu])
      have h := middle_signed_product_price q hq hu u1 hW hR hQ
      have score : -R*u-u^2/2*((1-2*(b.imag:ℝ))*W)+u^3/3*W+u^4/(4*(1-u))*W ≤ -E := by
        have e : u^4/(4*(1-u))*W=(u^2*W)*(u*(u/(4*(1-u)))) := by ring
        rw [e]
        rw [mul_pow,hX] at qv
        dsimp only [C] at qv
        dsimp only [E]
        nlinarith only [lower,qv,mul_le_mul_of_nonneg_left cv (mul_nonneg (sq_nonneg u) wp.le)]
      have bound := middle_deleted_price_of_full q hq hu u1 (mul_one u) hW (h.trans (Real.exp_le_exp.mpr score))
      apply price_of_exp wp.le cap _ _ (by push_cast;positivity [sub_pos.mpr v1])
      push_cast
      apply bound.trans (mul_le_mul_of_nonneg_left _ wp.le)
      dsimp only [E,C,v]
      rw [div_eq_mul_inv,one_div,mul_comm]
      have den : 1-v≤1-u := sub_le_sub_left uv 1
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      simpa only [one_div] using (inv_anti₀ (sub_pos.mpr v1) den)
    · simpa only [Rat.cast_ofNat] using cap

end Borcea.ScaledDrift.Interior300
