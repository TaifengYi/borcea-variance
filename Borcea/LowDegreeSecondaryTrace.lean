import Borcea.LowDegreeTraceInputs
import Borcea.SeventeenTenths

namespace Borcea.LowDegreeCover
open BorceaVariance FiniteCells FiniteExclusions FiniteExclusions.OrdinaryAngular

/-- The secondary ordinary-row call uses the 41/25 moment and its 101/100 budget. -/
def secondaryTrace? {m : ℕ} (T : OrdinaryTable (m+1)) (id : ℕ) (power logN : ℚ)
    (b : Cell) (R : ℚ) : Option ℚ :=
  (T.getRow id).bind fun row =>
    let p := row.p
    let budget : ℚ := 101/100*((m:ℚ)+1)
    if p.others=m-1 ∧ p.budget=budget ∧ p.num=41 ∧ p.den=25 ∧ 0≤p.ell ∧
        0≤p.d ∧ 0≤p.k ∧ 0≤p.L ∧ p.mark.lo≤b.a.lo ∧ b.a.hi≤p.mark.hi ∧
        0≤b.a.lo ∧ 0≤power ∧ power^25≤b.a.lo^41 then
      some (p.C+p.d*b.a.hi/m+p.k*b.r.hi/2+p.L*(budget-power)/m-
        logN/m+p.ell*traceUpper m b R)
    else none

theorem secondaryTrace_sound {m : ℕ} (hm : 4≤m) (hn : m+1≤23) (T : OrdinaryTable (m+1))
    (id : ℕ) (power logN : ℚ) (w : Configuration m) (hz : ∑j,w.z j=0) (c : ℂ)
    (hc : ∑j,‖w.z j-c‖^(17/10:ℝ)≤(m+1:ℕ)) (b : Cell) (hw : w.inCell b)
    {R J : ℚ} (hR : (R:ℝ)≤(mean w.q).re) (hlog : (logN:ℝ)≤Real.log ((m:ℝ)+1))
    (ok : secondaryTrace? T id power logN b R=some J) : w.meanLog≤(J:ℝ) := by
  unfold secondaryTrace? at ok
  rw [Option.bind_eq_some_iff] at ok
  obtain ⟨row,_,ok⟩ := ok
  dsimp only at ok
  split at ok
  · rename_i valid
    obtain ⟨ho,hbudget,hnum,hden,hell,hd,hk,hL,lo,hi,al,p0,pw⟩ := valid
    cases ok
    have hmass : massExp row.p=41/25 := by simp [massExp,hnum,hden]
    have hs : row.p.SiteSupport T.domain := by
      cases row.checked with
      | rays pos neg he hL hd h2 hp hn => exact row.p.of_rays _ pos neg he hL hd h2 hp hn
      | angular cover h => exact row.p.of_angular _ cover h
    have domainAt (j : Fin m) : T.domain.Contains ‖(w.a:ℂ)-w.z (w.mark.succAbove j)‖ := by
      obtain ⟨l,u⟩ := w.ordinary_domain hm hn hz c hc j
      refine ⟨le_trans ?_ l,u.trans (by exact_mod_cast T.upper)⟩
      have lower := (Rat.cast_le (K:=ℝ)).mpr T.lower
      split_ifs at lower ⊢ <;> simpa using lower
    have bud : (101/100:ℝ)*((m:ℝ)+1)≤row.p.budget := by rw [hbudget]; push_cast; rfl
    have hb : ∑j,‖w.z j‖^(massExp row.p)≤(101/100:ℝ)*((m:ℝ)+1) := by
      rw [hmass]
      simpa only [Nat.cast_add,Nat.cast_one] using MomentCertificate.seventeenTenths_secondBudget w.z c hz hc
    have hpow : (power:ℝ)≤w.a^(41/25:ℝ) := by
      apply (pow_le_pow_iff_left₀ (by exact_mod_cast p0) (Real.rpow_nonneg w.nonneg _)
        (by decide : (25:ℕ)≠0)).mp
      rw [← Real.rpow_mul_natCast w.nonneg,show (41/25:ℝ)*(25:ℕ)=(41:ℕ) by norm_num,Real.rpow_natCast]
      have hfirst : (power:ℝ)^25≤(b.a.lo:ℝ)^41 := by exact_mod_cast pw
      exact hfirst.trans (pow_le_pow_left₀ (by exact_mod_cast al) hw.1.1 41)
    have phy := row.p.log_average T.domain hs (by omega) ho (by rw [hmass]; norm_num) hk hell hL
      w.z w.mark w.a w.nonneg w.atMark ⟨(Rat.cast_le.mpr lo).trans hw.1.1,hw.1.2.trans (Rat.cast_le.mpr hi)⟩
      hz w.simple w.critical w.enumeration _ hb bud domainAt hR
    have mp : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
    have d := mul_le_mul_of_nonneg_left hw.1.2 (Rat.cast_nonneg.mpr hd : (0:ℝ)≤row.p.d)
    have k := mul_le_mul_of_nonneg_left hw.2.1.2 (Rat.cast_nonneg.mpr hk : (0:ℝ)≤row.p.k)
    have ell := mul_le_mul_of_nonneg_left (traceUpper_sound w b hw R)
      (Rat.cast_nonneg.mpr hell : (0:ℝ)≤row.p.ell)
    have L := mul_le_mul_of_nonneg_left hpow (Rat.cast_nonneg.mpr hL : (0:ℝ)≤row.p.L)
    rw [hmass] at phy
    change Real.log ((m:ℝ)+1)+(∑j,Real.log ‖(w.a:ℂ)-w.critical j‖) ≤
      (m:ℝ)*row.p.C+row.p.d*w.a+row.p.k*(m:ℝ)*‖mean w.q‖/2+
      row.p.L*((101/100:ℝ)*((m:ℝ)+1)-w.a^(41/25:ℝ))+
      row.p.ell*(m:ℝ)*(secondMoment w.q-(m:ℝ)/4*(2*(max (R:ℝ) 0)^2-‖mean w.q‖^2))/3 at phy
    unfold Configuration.meanLog
    push_cast
    apply (div_le_iff₀ mp).mpr
    simp only [add_mul,sub_mul,div_mul_cancel₀ _ mp.ne']
    linarith only [phy,d,mul_le_mul_of_nonneg_left k mp.le,L,
      mul_le_mul_of_nonneg_left ell mp.le,hlog]
  · contradiction

end Borcea.LowDegreeCover
