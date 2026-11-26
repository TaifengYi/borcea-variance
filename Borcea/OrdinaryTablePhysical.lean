import Borcea.OrdinaryRowData
import Borcea.OrdinaryProfilePhysical
import Borcea.LowDegreeOrdinaryDomain
import Borcea.LowDegreeLogBounds

namespace Borcea.LowDegreeCover

open BorceaVariance FiniteCells FiniteExclusions FiniteExclusions.OrdinaryAngular

structure OrdinaryTable (n : ℕ) where
  domain : Interval
  lower : domain.lo≤(if n≤6 then 1 else 6/(n:ℚ))
  upper : 45≤domain.hi
  getRow : ℕ → Option (OrdinaryRow domain)

def OrdinaryTable.usable {n : ℕ} (T : OrdinaryTable n) (row : OrdinaryRow T.domain) : Bool :=
  let p := row.p
  decide (p.others=n-2 ∧ p.budget=n ∧ p.num=11 ∧ p.den=7 ∧ 0≤p.ell ∧
    0≤p.d ∧ 0≤p.k ∧ 0≤p.L)

def OrdinaryTable.lookup {n : ℕ} (T : OrdinaryTable n) (id : ℕ) : Option OrdinaryBound :=
  ((T.getRow id).filter T.usable).map (fun row => row.p.raw)

/-- A table may carry both first and second ordinary inverse traces. The last
term accepts any verified upper bound for the signed second trace. -/
theorem OrdinaryTable.meanLog {m : ℕ} (T : OrdinaryTable (m+1)) (hm : 4≤m) (hn : m+1≤23)
    {id : ℕ} {r : OrdinaryBound} (hit : T.lookup id=some r)
    (w : Configuration m) (hz : ∑j,w.z j=0) (c : ℂ)
    (hc : ∑j,‖w.z j-c‖^(17/10:ℝ)≤(m+1:ℕ)) (b : Cell) (hw : w.inCell b)
    (hlo : r.mark.lo≤b.a.lo) (hhi : b.a.hi≤r.mark.hi) {power β W : ℝ}
    (hp : power≤w.a^(11/7:ℝ)) (hβ : β≤(mean w.q).re)
    (hW : r.ell=0 ∨ (secondMoment w.q-(m:ℝ)/4*(2*(max β 0)^2-‖mean w.q‖^2))/3≤W) :
    w.meanLog ≤ (r.C:ℝ)+r.c*(b.a.hi:ℝ)/m+r.k*(b.r.hi:ℝ)/2+
      r.L*(((m:ℝ)+1)-power)/m-Real.log ((m:ℝ)+1)/m+r.ell*W := by
  obtain ⟨row,hrow,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨hothers,hbudget,hnum,hden,hell,hd,hk,hL⟩ :=
    of_decide_eq_true (Option.filter_eq_some_iff.mp hrow).2
  have hmass : massExp row.p=11/7 := by simp [massExp,hnum,hden]
  have hs : row.p.SiteSupport T.domain := by
    cases row.checked with
    | rays pos neg he hL hd h2 hp hn => exact row.p.of_rays _ pos neg he hL hd h2 hp hn
    | angular cover h => exact row.p.of_angular _ cover h
  have mark : row.p.mark.Contains w.a :=
    ⟨(Rat.cast_le.mpr hlo).trans hw.1.1,hw.1.2.trans (Rat.cast_le.mpr hhi)⟩
  have domainAt (j : Fin m) : T.domain.Contains ‖(w.a:ℂ)-w.z (w.mark.succAbove j)‖ := by
    have h := w.ordinary_domain hm hn hz c hc j
    obtain ⟨h1,h2⟩ := h
    refine ⟨le_trans ?_ h1,h2.trans (by exact_mod_cast T.upper)⟩
    have low := (Rat.cast_le (K:=ℝ)).mpr T.lower
    split_ifs at low ⊢ <;> simpa using low
  have bud : ((m:ℝ)+1)≤row.p.budget := by rw [hbudget]; norm_num
  have hb : ∑j,‖w.z j‖^(massExp row.p)≤(m:ℝ)+1 := by
    rw [hmass]; simpa only [Nat.cast_add,Nat.cast_one] using MomentCertificate.seventeenTenths_sharpBudget w.z c hz hc
  have phy := row.p.log_average T.domain hs (by omega) (by omega) (by rw [hmass]; norm_num)
    hk hell hL w.z w.mark w.a w.nonneg w.atMark mark hz w.simple w.critical w.enumeration
    ((m:ℝ)+1) hb bud domainAt hβ
  let E := (secondMoment w.q-(m:ℝ)/4*(2*(max β 0)^2-‖mean w.q‖^2))/3
  change Real.log ((m:ℝ)+1)+_≤(m:ℝ)*row.p.C+row.p.d*w.a+
    row.p.k*(m:ℝ)*‖mean w.q‖/2+row.p.L*(((m:ℝ)+1)-w.a^(massExp row.p))+
    row.p.ell*(m:ℝ)*(secondMoment w.q-(m:ℝ)/4*(2*(max β 0)^2-‖mean w.q‖^2))/3 at phy
  rw [hmass] at phy
  have hmp : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have ell : (row.p.ell:ℝ)*E≤row.p.ell*W := by
    rcases hW with he | hu
    · change row.p.ell=0 at he; simp [he]
    · exact mul_le_mul_of_nonneg_left hu (by exact_mod_cast hell)
  have d := mul_le_mul_of_nonneg_left hw.1.2 (show 0≤(row.p.d:ℝ) by exact_mod_cast hd)
  have k := mul_le_mul_of_nonneg_left hw.2.1.2 (show 0≤(row.p.k:ℝ) by exact_mod_cast hk)
  have l := mul_le_mul_of_nonneg_left hp (show 0≤(row.p.L:ℝ) by exact_mod_cast hL)
  have km := mul_le_mul_of_nonneg_left k hmp.le
  have em := mul_le_mul_of_nonneg_left ell hmp.le
  dsimp only [E] at em
  change (∑j,Real.log ‖(w.a:ℂ)-w.critical j‖)/(m:ℝ) ≤
    (row.p.C:ℝ)+row.p.d*(b.a.hi:ℝ)/m+row.p.k*(b.r.hi:ℝ)/2+
    row.p.L*(((m:ℝ)+1)-power)/m-Real.log ((m:ℝ)+1)/m+row.p.ell*W
  apply (div_le_iff₀ hmp).mpr
  simp only [add_mul,sub_mul,div_mul_cancel₀ _ hmp.ne']
  linarith only [phy,d,km,l,em]

end Borcea.LowDegreeCover
