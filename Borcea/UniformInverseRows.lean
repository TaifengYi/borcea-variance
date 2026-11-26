import Borcea.LowDegreeOrdinaryDomain
import Borcea.LowDegreeLogBounds
import Borcea.OrdinaryRayChecker
import Borcea.OrdinaryTraceSupport
import Borcea.SeventeenFiniteClosureChecker

namespace Borcea.FiniteExclusions.UniformInverseRows
open BorceaVariance FiniteCells LowDegreeCover OrdinaryRays CentroidCover

/-- A continuous inverse trace support with a rational marked-moment lower
bound. The two certificates cover the full radial interval. -/
structure Row where
  p : Profile
  lower : ℚ
  mass : ℚ
  secondary : Bool
  pos : OrdinaryRays.Certificate
  neg : OrdinaryRays.Certificate

def exponent (r : Row) : ℚ := if r.secondary then 41/25 else 11/7

def budget (r : Row) : ℚ := if r.secondary then 101/100 else 1

def Row.valid (r : Row) : Bool := decide (
  0 < r.p.den ∧ (r.p.num:ℚ)/r.p.den=exponent r ∧
  0≤r.p.k ∧ 0≤r.p.L ∧ 0≤r.p.d ∧ 0≤r.p.mark.lo ∧ 0≤r.mass ∧ r.mass^r.p.den≤r.p.mark.lo^r.p.num) &&
  r.pos.accepts r.p true ⟨r.lower,45⟩ && r.neg.accepts r.p false ⟨r.lower,45⟩

def Row.delta (r : Row) (t : Band) (b : Box) : ℚ :=
  max ((t.lo:ℚ)*r.p.C) ((t.hi:ℚ)*r.p.C)+r.p.d*b.ah+
    r.p.k*t.hi*b.rh/2+r.p.L*(budget r*((t.hi:ℚ)+1)-r.mass)-t.logLower

def covers (r : Row) (t : Band) (b : Box) : Bool := decide (
  r.lower≤6/((t.hi:ℚ)+1) ∧ r.p.mark.lo≤b.al ∧ b.ah≤r.p.mark.hi)

theorem Row.meanLog_le {m : ℕ} (r : Row) (valid : r.valid=true) (t : Band) (hL : 6≤t.lo)
    (hLm : t.lo≤m) (hmH : m≤t.hi) (hH : t.hi≤42) (hlog : (t.logLower:ℝ)≤Real.log ((m:ℝ)+1))
    (w : Configuration m) (hz : ∑j,w.z j=0) (c : ℂ)
    (hc : ∑j,‖w.z j-c‖^(17/10:ℝ)≤(m+1:ℕ)) (b : Box)
    (hb : b.Contains w.a ‖mean w.q‖ (secondMoment w.q)) (use : covers r t b=true) :
    w.meanLog ≤ ((max 0 (r.delta t b)/(t.lo:ℚ):ℚ):ℝ) := by
  obtain ⟨hpos,hneg⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨scal,hpos⟩ := Bool.and_eq_true_iff.mp hpos
  obtain ⟨hd,he,hk,hL',hc',hA,hu,hu'⟩ := of_decide_eq_true scal
  obtain ⟨hdomain,hAl,hAh⟩ := of_decide_eq_true use
  let e : ℝ := (r.p.num:ℝ)/r.p.den
  have he' : e=(exponent r:ℝ) := by dsimp only [e]; simpa only [Rat.cast_div,Rat.cast_natCast] using congrArg (fun v : ℚ => (v:ℝ)) he
  have exp0 : 0≤e := by dsimp [e]; positivity
  have exp2 : e≤2 := by rw [he']; cases h : r.secondary <;> norm_num [exponent,h]
  have hmass : ∑j,‖w.z j‖^e ≤ (budget r:ℝ)*((m:ℝ)+1) := by
    rw [he']
    cases h : r.secondary with
    | false =>
      simpa only [exponent,budget,h,Bool.false_eq_true,ite_false,Rat.cast_div,Rat.cast_ofNat,
        Rat.cast_one,one_mul,Nat.cast_one,Nat.cast_add] using MomentCertificate.seventeenTenths_sharpBudget w.z c hz hc
    | true =>
      simpa only [exponent,budget,h,ite_true,Rat.cast_div,Rat.cast_ofNat,Nat.cast_one,Nat.cast_add]
        using MomentCertificate.seventeenTenths_secondBudget w.z c hz hc
  have hmark : r.p.mark.Contains w.a :=
    ⟨(Rat.cast_le.mpr hAl).trans hb.1,hb.2.1.trans (Rat.cast_le.mpr hAh)⟩
  have hn : 0<m := by omega
  have mpos : (0:ℝ)<m := by exact_mod_cast hn
  have Lpos : (0:ℝ)<t.lo := by exact_mod_cast (show 0<t.lo by omega)
  have mlo : (t.lo:ℝ)≤m := by exact_mod_cast hLm
  have upper : (m:ℝ)≤t.hi := by exact_mod_cast hmH
  have kpos : (0:ℝ)≤r.p.k := by exact_mod_cast hk
  have lpos : (0:ℝ)≤r.p.L := by exact_mod_cast hL'
  have lower (j : Fin m) : (⟨r.lower,45⟩:Interval).Contains ‖(w.a:ℂ)-w.z (w.mark.succAbove j)‖ := by
    have dom := w.ordinary_domain_of_le_43 (by omega) (by omega) hz c hc j
    simp only [if_neg (show ¬m+1≤6 by omega)] at dom
    refine ⟨(show (r.lower:ℝ)≤6/((t.hi:ℝ)+1) by simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_add,Rat.cast_natCast,Rat.cast_one] using (Rat.cast_le (K:=ℝ)).mpr hdomain).trans
      ((div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [upper])).trans dom.1),
      by simpa using dom.2⟩
  have physical := ordinary_trace_log_support hn w.z w.mark w.a w.nonneg w.atMark hz w.simple
    w.critical w.enumeration (d:=(r.p.d:ℝ)) (ℓ:=0) (C:=(r.p.C:ℝ)) kpos le_rfl lpos hmass
    (b:=(mean w.q).re) le_rfl
  have sites j : Real.log ‖(w.a:ℂ)-w.z (w.mark.succAbove j)‖-
      (r.p.k:ℝ)*((w.a:ℂ)-w.z (w.mark.succAbove j))⁻¹.re+
      r.p.d*(w.z (w.mark.succAbove j)).re-r.p.L*‖w.z (w.mark.succAbove j)‖^e≤r.p.C := by
    have near := w.ordinary_domain_of_le_43 (by omega) (by omega) hz c hc j
    simp only [if_neg (show ¬m+1≤6 by omega)] at near
    apply support_of_rays exp0 exp2 lpos _ (norm_pos_iff.mp ((by positivity : (0:ℝ)<6/(m+1)).trans_le near.1))
    rintro sg (rfl|rfl)
    · simpa [signVal,e] using r.pos.sound _ hpos hmark (lower j)
    · simpa [signVal,e] using r.neg.sound _ hneg hmark (lower j)
  specialize physical (by intro j; simpa only [zero_mul,sub_zero] using sites j)
  simp only [zero_mul,zero_div,add_zero] at physical
  have mass0 : (r.mass:ℝ)≤w.a^e := by
    apply (pow_le_pow_iff_left₀ (show (0:ℝ)≤r.mass by exact_mod_cast hu) (Real.rpow_nonneg w.nonneg _) hd.ne').mp
    have dpos : (r.p.den:ℝ)≠0 := by exact_mod_cast hd.ne'
    rw [←Real.rpow_mul_natCast w.nonneg]
    rw [show e*(r.p.den:ℝ)=(r.p.num:ℝ) by dsimp [e]; field_simp,Real.rpow_natCast]
    exact (show (r.mass:ℝ)^r.p.den≤(r.p.mark.lo:ℝ)^r.p.num by exact_mod_cast hu').trans
      (pow_le_pow_left₀ (by exact_mod_cast hA) hmark.1 _)
  have cost0 : (0:ℝ)≤budget r := by cases h : r.secondary <;> norm_num [budget,h]
  have budgetB := sub_le_sub (mul_le_mul_of_nonneg_left (add_le_add_right upper 1) cost0) mass0
  have constB : (m:ℝ)*r.p.C≤max ((t.lo:ℝ)*r.p.C) ((t.hi:ℝ)*r.p.C) := by
    rcases le_total 0 (r.p.C:ℝ) with h|h
    · exact (mul_le_mul_of_nonneg_right upper h).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_right mlo h).trans (le_max_left _ _)
  have kr := mul_le_mul_of_nonneg_left
    (mul_le_mul upper hb.2.2.2.1 (norm_nonneg _) (Nat.cast_nonneg _)) kpos
  have aB := mul_le_mul_of_nonneg_left hb.2.1 (show (0:ℝ)≤r.p.d by exact_mod_cast hc')
  have ps : (∑j,Real.log ‖(w.a:ℂ)-w.critical j‖)≤(r.delta t b:ℝ) := by
    unfold Row.delta
    push_cast
    change Real.log ((m:ℝ)+1)+(∑j,Real.log ‖(w.a:ℂ)-w.critical j‖)≤
      (m:ℝ)*r.p.C+r.p.d*w.a+r.p.k*m*‖mean w.q‖/2+
      r.p.L*((budget r:ℝ)*((m:ℝ)+1)-w.a^e) at physical
    linarith only [physical,hlog,aB,mul_le_mul_of_nonneg_left budgetB lpos,constB,kr]
  change _/(m:ℝ)≤_
  push_cast
  exact (div_le_div_of_nonneg_right (ps.trans (le_max_right 0 _)) mpos.le).trans
    (div_le_div_of_nonneg_left (le_max_left 0 _) Lpos mlo)

end Borcea.FiniteExclusions.UniformInverseRows

