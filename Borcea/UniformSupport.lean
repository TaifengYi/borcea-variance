import Borcea.UniformInverseRows
import Borcea.CentroidWideOffsets
import Borcea.LowDegreeJensen
import Borcea.LowDegreeWitnesses
import Borcea.CriticalRayUniformPhysical
import Borcea.CriticalRayUniformTailPhysical
import Borcea.CriticalRayPureMoment

namespace Borcea.LowDegreeCover.UniformBoxes
open BorceaVariance FiniteExclusions FiniteCells CentroidCover CriticalRayCertificate

abbrev RowBank := ℕ → {r : UniformInverseRows.Row // r.valid=true}

inductive LogKind where
  | jensen (logIndex : ℕ)
  | wide
  | ordinary (index : ℕ)
  deriving Inhabited

def logCheck (m : ℕ) (b : Box) (U V logN J : ℚ) (rows : RowBank) (logs : ℕ → LogRow) :
    LogKind → Bool
  | .jensen idx =>
    let Y := ((m:ℚ)+1)/m*(U+b.ah^2)
    decide (0<Y ∧ Y≤(logs idx).x ∧ (logs idx).cap/2-logN/m≤J)
  | .wide =>
    let R := WideLog.markedRegister
    decide (b.ah≤R.upper b.ah ∧ R.cap b.ah+(R.offset b.ah-logN)/m≤J)
  | .ordinary i =>
    let r := (rows i).val
    let t : Band := ⟨m,m,V,logN⟩
    UniformInverseRows.covers r t b && decide (max 0 (r.delta t b)/(m:ℚ)≤J)

theorem logCheck_sound {m : ℕ} (hm : 6≤m) (h39 : m≤39) (w : Configuration m) (b : Box)
    (hz : ∑j,w.z j=0) (c : ℂ) (hc : ∑j,‖w.z j-c‖^(17/10:ℝ)≤(m+1:ℕ))
    (hw : b.Contains w.a ‖mean w.q‖ (secondMoment w.q))
    {U V logN J : ℚ} (hu : (∑j,‖w.z j‖^2)/((m:ℝ)+1) ≤ (U:ℝ))
    (hl : (logN:ℝ)≤Real.log ((m:ℝ)+1)) (rows : RowBank) (logs : ℕ→LogRow)
    (kind : LogKind) (hit : logCheck m b U V logN J rows logs kind=true) : w.meanLog≤(J:ℝ) := by
  have mpos : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  cases kind with
  | jensen idx =>
    obtain ⟨hp,hy,bound⟩ := of_decide_eq_true hit
    have p := (Rat.cast_pos (K:=ℝ)).mpr hp
    have lg := Support.logUpper_sound (logs idx).valid p (Rat.cast_le.mpr hy)
    push_cast at p lg
    have base := w.meanLog_jensen (by omega) hz hu hw.2.1 p
    have bnd := (Rat.cast_le (K:=ℝ)).mpr bound
    push_cast at bnd
    linarith only [lg,base,bnd,div_le_div_of_nonneg_right hl mpos.le]
  | wide =>
    obtain ⟨above,bound⟩ := of_decide_eq_true hit
    have h := (WideLog.marked_supports (by omega : 2≤m+1) w.z w.mark w.a w.nonneg w.atMark c hz hc
      w.simple b.ah hw.2.1 above).2
    simp only [Nat.add_sub_cancel] at h
    have x := physical_critical_log_sum w.z w.mark w.atMark w.critical w.enumeration (fun j => (w.far j).le)
    have bnd := (Rat.cast_le (K:=ℝ)).mpr bound
    push_cast at bnd
    change _/(m:ℝ)≤_
    apply (div_le_iff₀ mpos).mpr
    have y := (div_le_iff₀ mpos).mp (le_sub_iff_add_le'.mpr bnd)
    linarith only [h,x,hl,y]
  | ordinary i =>
    obtain ⟨cov,cap⟩ := Bool.and_eq_true_iff.mp hit
    have res := (rows i).1.meanLog_le (rows i).2 (⟨m,m,V,logN⟩:Band) hm le_rfl le_rfl (by dsimp;omega)
      hl w hz c hc b hw cov
    exact res.trans (Rat.cast_le.mpr (of_decide_eq_true cap))

def secondaryCap (m : ℕ) : ℚ := 101/100-(328/625)*(2/5)/m

private theorem secondaryCap_sound {m : ℕ} (hm : 0<m) (h39 : m≤39) {U : ℝ} (hU : 1≤U) :
    criticalBudget1710 true m U ≤ (secondaryCap m:ℝ) := by
  have h40 : (m:ℝ)+1≤40 := by exact_mod_cast (show m+1≤40 by omega)
  have p := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0≤(m:ℝ)+1) h40 63)
    (by norm_num : (0:ℝ)≤(2/5:ℝ)^275)
  have hq : (2/5:ℚ)^275*(40:ℚ)^63 ≤ 1 := by decide +kernel
  have hr := (Rat.cast_le (K:=ℝ)).mpr hq
  push_cast at hr
  have b := secondary_budget_le hm (M:=m) (b:=2/5) le_rfl hU (by norm_num) (p.trans hr)
  simpa [secondaryCap] using b

inductive CriticalKind where
  | none
  | first (j : Fin 160) (side : Fin 2)
  | tail (j : Fin 64) (side : Fin 2)
  deriving Inhabited

def affine (p : CriticalRayCertificate.Row) (b : Box) (T : ℚ) : ℚ :=
  p.C+min (p.c₁*b.al) (p.c₁*b.ah)+min (p.c₂*b.sl) (p.c₂*b.sh)-p.L*T

def critFloor (m : ℕ) (b : Box) : CriticalKind → ℚ
  | .none => -1
  | .first j side =>
    if (32+(j.val:ℚ))/128≤b.al ∧ b.ah≤(33+(j.val:ℚ))/128 ∧ b.ah≤4 then
      affine (Uniform.coeff j side) b (secondaryCap m) else -1
  | .tail j side =>
    if (192+(j.val:ℚ))/128≤b.al ∧ b.ah≤(193+(j.val:ℚ))/128 ∧ b.ah≤4 then
      affine (UniformTail.coeff j side) b (secondaryCap m) else -1

private theorem interval_product {x l h y : ℝ} (lo : l≤y) (hi : y≤h) : min (x*l) (x*h)≤x*y := by
  rcases le_total 0 x with p|p
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left lo p)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hi p)

theorem critFloor_sound {m : ℕ} (hm : 0<m) (h39 : m≤39) (w : Configuration m) (b : Box)
    (hz : ∑j,w.z j=0) (c : ℂ) (hc : ∑j,‖w.z j-c‖^(17/10:ℝ)≤(m+1:ℕ))
    (hw : b.Contains w.a ‖mean w.q‖ (secondMoment w.q))
    (hf : 1≤(∑j,‖w.z j‖^2)/((m:ℝ)+1)) (kind : CriticalKind) :
    (critFloor m b kind:ℝ)≤(mean w.q).re := by
  have norm1 := QuadraticTangZhang.norm_meanComplex_le_one hm w.q
    (secondMoment_reciprocal_lt_one hm w.a w.critical w.far).le
  have fallback : ((-1:ℚ):ℝ)≤(mean w.q).re := by
    push_cast
    linarith only [norm1,Complex.abs_re_le_norm (mean w.q),neg_abs_le (mean w.q).re]
  have use (p : CriticalRayCertificate.Row) (phys :
      (p.C:ℝ)+p.c₁*w.a+p.c₂*secondMoment w.q-p.L*(secondaryCap m:ℝ)≤(mean w.q).re) :
      (affine p b (secondaryCap m):ℝ)≤(mean w.q).re := by
    unfold affine
    push_cast
    linarith only [phys,interval_product (x:=(p.c₁:ℝ)) hw.1 hw.2.1,
      interval_product (x:=(p.c₂:ℝ)) hw.2.2.2.2.1 hw.2.2.2.2.2]
  cases kind with
  | none => exact fallback
  | first j side =>
    simp only [critFloor]
    split_ifs with ok
    · obtain ⟨lo,hi,ha⟩ := ok
      have lower := (Rat.cast_le (K:=ℝ)).mpr lo
      have upper := (Rat.cast_le (K:=ℝ)).mpr hi
      push_cast at lower upper
      apply use
      exact Uniform.physical_floor1710_of_budget hm (by omega) w.a w.nonneg
        (hw.2.1.trans (by exact_mod_cast ha)) w.z c hz hc w.critical w.enumeration (fun j=>(w.far j).le)
        j side (lower.trans hw.1) (hw.2.1.trans upper) (secondaryCap_sound hm h39 hf)
    · exact fallback
  | tail j side =>
    simp only [critFloor]
    split_ifs with ok
    · obtain ⟨lo,hi,ha⟩ := ok
      have lower := (Rat.cast_le (K:=ℝ)).mpr lo
      have upper := (Rat.cast_le (K:=ℝ)).mpr hi
      push_cast at lower upper
      apply use
      exact UniformTail.physical_floor1710_of_budget hm (by omega) w.a w.nonneg
        (hw.2.1.trans (by exact_mod_cast ha)) w.z c hz hc w.critical w.enumeration (fun j=>(w.far j).le)
        j side (lower.trans hw.1) (hw.2.1.trans upper) (secondaryCap_sound hm h39 hf)
    · exact fallback

end Borcea.LowDegreeCover.UniformBoxes
