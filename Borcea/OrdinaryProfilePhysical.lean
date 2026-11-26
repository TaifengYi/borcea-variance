import Borcea.OrdinaryAngularChecker
import Borcea.LowDegreeCoverTypes

namespace Borcea.FiniteExclusions.OrdinaryAngular
open BorceaVariance FiniteCells OrdinaryRays

def TraceProfile.raw (p : TraceProfile) : LowDegreeCover.OrdinaryBound :=
  ⟨p.mark,p.C,p.d,p.k,p.L,p.ell,p.num,p.den⟩

def TraceProfile.SiteSupport (p : TraceProfile) (domain : Interval) : Prop :=
  ∀ (a : ℝ) (x : ℂ), p.mark.Contains a → domain.Contains ‖(a:ℂ)-x‖ → (a:ℂ)-x≠0 →
    a^(massExp p)+‖x‖^(massExp p)+(p.others:ℝ)*(‖(a:ℂ)+x‖/(p.others:ℝ))^(massExp p) ≤ p.budget →
    let w := ((a:ℂ)-x)⁻¹
    Real.log ‖(a:ℂ)-x‖-(p.k:ℝ)*w.re-(p.ell:ℝ)*(w^2).re+(p.d:ℝ)*x.re-(p.L:ℝ)*‖x‖^(massExp p) ≤ p.C

theorem TraceProfile.of_rays (p : TraceProfile) (domain : Interval) (positive negative : Certificate)
    (hell : p.ell=0) (hL : 0≤p.L) (hd : 0<p.den) (h2 : p.num≤2*p.den)
    (hp : positive.accepts p.toProfile true domain) (hn : negative.accepts p.toProfile false domain) :
    p.SiteSupport domain := by
  intro a x ha hy hne _
  have hd' : (0:ℝ)<p.den := by exact_mod_cast hd
  have h2' : (p.num:ℝ)≤2*p.den := by exact_mod_cast h2
  dsimp only
  rw [hell,Rat.cast_zero,zero_mul,sub_zero]
  apply support_of_rays (t:=massExp p) (by dsimp [massExp]; positivity) ((div_le_iff₀ hd').mpr h2')
    (by exact_mod_cast hL) x hne
  rintro sg (rfl|rfl)
  · simpa only [signVal,ite_true,Rat.cast_one,massExp] using positive.sound domain hp ha hy
  · simpa only [signVal,Bool.false_eq_true,ite_false,Rat.cast_neg,Rat.cast_one,massExp] using negative.sound domain hn ha hy

theorem TraceProfile.of_angular (p : TraceProfile) (domain : Interval) (cover : RadialCover)
    (hc : cover.accepts p domain) : p.SiteSupport domain := by
  intro a x ha hy hne hb
  let Y := (a:ℂ)-x
  let y := ‖Y‖
  let v := Y.re/y
  obtain ⟨hlo,hhi,hx,hi,hii,hp,hq⟩ := ordinary_trace_coordinates a x hne
  change ‖x‖^2 = radialSq a y v at hp
  have hq' : ‖(a:ℂ)+x‖^2 = radialSq (2*a) y v := by
    dsimp only [radialSq]
    change ‖(a:ℂ)+x‖^2=(2*a)^2+y^2-4*a*y*v at hq
    linarith only [hq]
  have hpower (r : ℝ) (hr : 0≤r) : (r^2)^(massExp p/2) = r^(massExp p) := by
    rw [← Real.rpow_natCast_mul hr]; congr 1; push_cast; ring
  have hcost : BudgetAt p a y v := by
    unfold BudgetAt
    rw [← hp,← hq',← div_pow,hpower _ (norm_nonneg _),hpower _ (by positivity)]
    exact hb
  have h := cover.sound p domain hc ha hy ⟨hlo,hhi⟩ hcost
  dsimp only [score] at h
  dsimp only
  change x.re=a-y*v at hx
  change Y⁻¹.re=v/y at hi
  change (Y⁻¹^2).re=(2*v^2-1)/y^2 at hii
  rw [← hx,← hi,← hii,← hp,hpower _ (norm_nonneg _)] at h
  exact h

/-- Summing the checked site supports yields the marked log upper bound in
the degree checker, including the signed second ordinary inverse trace. -/
theorem TraceProfile.log_average (p : TraceProfile) (domain : Interval) (hs : p.SiteSupport domain)
    {m : ℕ} (hm : 2≤m) (hothers : p.others=m-1) (ht : 1≤massExp p)
    (hk : 0≤p.k) (hell : 0≤p.ell) (hL : 0≤p.L) (z : Fin (m+1) → ℂ)
    (i : Fin (m+1)) (a : ℝ) (ha : 0≤a) (hi : z i=(a:ℂ)) (har : p.mark.Contains a)
    (hz : ∑ j,z j=0) (hd : (rootPoly z).derivative.eval (z i)≠0)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (budget : ℝ) (hbud : ∑ j,‖z j‖^(massExp p)≤budget) (hbud' : budget≤(p.budget:ℝ))
    (hdomain : ∀ j : Fin m, domain.Contains ‖(a:ℂ)-z (i.succAbove j)‖)
    {β : ℝ} (hβ : β≤(mean (reciprocalFamily a ζ)).re) :
    let q := reciprocalFamily a ζ
    Real.log ((m:ℝ)+1)+(∑ j,Real.log ‖(a:ℂ)-ζ j‖) ≤
      (m:ℝ)*p.C+p.d*a+p.k*(m:ℝ)*‖mean q‖/2+p.L*(budget-a^(massExp p))+
      p.ell*(m:ℝ)*(secondMoment q-(m:ℝ)/4*(2*(max β 0)^2-‖mean q‖^2))/3 := by
  apply ordinary_trace_log_support (by omega) z i a ha hi hz hd ζ hζ
    (by exact_mod_cast hk) (by exact_mod_cast hell) (by exact_mod_cast hL) hbud hβ
  intro j
  have hx : (a:ℂ)-z (i.succAbove j)≠0 := by
    have hmark := norm_ne_zero_iff.mpr hd
    have hprod : ‖(rootPoly z).derivative.eval (z i)‖ = ∏ j, ‖(a:ℂ)-z (i.succAbove j)‖ := by
      let Q := rootPoly (fun j => z (i.succAbove j))
      have hfac : rootPoly z=(Polynomial.X-Polynomial.C (a:ℂ))*Q := by
        simp only [Q,rootPoly,Fin.prod_univ_succAbove (fun j => Polynomial.X-Polynomial.C (z j)) i,hi]
      rw [hfac,hi,Polynomial.derivative_mul,Polynomial.derivative_X_sub_C,one_mul]
      simp [Q,rootPoly,Polynomial.eval_prod,norm_prod]
    exact norm_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp (hprod ▸ hmark) j (Finset.mem_univ j))
  have hj := ordinary_site_budget (by omega : 3≤m+1) z i (i.succAbove j) (Fin.succAbove_ne _ _) hz ht hbud
  dsimp only at hj
  have hc : m+1-2=p.others := by omega
  rw [hc,hi,Complex.norm_real,Real.norm_of_nonneg ha] at hj
  exact hs a (z (i.succAbove j)) har (hdomain j) hx (hj.trans hbud')

end Borcea.FiniteExclusions.OrdinaryAngular

namespace Borcea.LowDegreeCover
open FiniteCells FiniteExclusions.OrdinaryAngular

structure OrdinaryCertifiedEntry (domain : Interval) where
  p : TraceProfile
  support : p.SiteSupport domain

end Borcea.LowDegreeCover
