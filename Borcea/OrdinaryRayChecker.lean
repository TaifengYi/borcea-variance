import Borcea.OrdinaryRays

namespace Borcea.FiniteExclusions.OrdinaryRays

open FiniteCells Support

structure Profile where
  num : ℕ
  den : ℕ
  k : ℚ
  d : ℚ
  L : ℚ
  C : ℚ
  mark : Interval

structure Tangents where
  atLog : ℚ
  logCap : ℚ
  root : ℚ
  sign : Bool
  deriving Inhabited

def signVal (b : Bool) : ℚ := if b then 1 else -1

def affineCap (v : ℚ) (I : Interval) := max (v*I.lo) (v*I.hi)

def rowUpper (p : Profile) (pos : Bool) (I : Interval) (t : Tangents) : ℚ :=
  let h := t.atLog
  let e := (p.num:ℚ)/p.den
  let a := p.d-p.L*e*t.root^(p.num-p.den)*signVal t.sign
  let u := if pos then p.k/h^2 else -p.k/(I.lo*I.hi)
  let v := if pos then -2*p.k/h else p.k*(I.lo+I.hi)/(I.lo*I.hi)
  t.logCap-1+v+p.L*(e-1)*t.root^p.num+
    affineCap a p.mark+affineCap (1/h+u-signVal pos*a) I

def leafOK (p : Profile) (pos : Bool) (I : Interval) (t : Tangents) : Bool :=
  decide (0<p.den ∧ p.den≤p.num ∧ 0≤p.k ∧ 0≤p.L ∧ 0<I.lo ∧ 0<t.root ∧ 0<t.atLog ∧
    logUpperOK t.atLog t.logCap ∧ rowUpper p pos I t ≤ p.C)

theorem affine_bound (v : ℚ) (I : Interval) {x : ℝ} (hx : I.Contains x) :
    (v:ℝ)*x ≤ (affineCap v I:ℝ) := by
  simp only [affineCap,Rat.cast_max,Rat.cast_mul]
  rcases le_total 0 (v:ℝ) with hv | hv
  · exact (mul_le_mul_of_nonneg_left hx.2 hv).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_left hx.1 hv).trans (le_max_left _ _)

private theorem reciprocal_upper (pos : Bool) {k y h l r : ℝ} (hk : 0≤k)
    (hl : 0<l) (hly : l≤y) (hyr : y≤r) (hh : 0<h) :
    -k*((signVal pos:ℝ)/y) ≤
      (if pos then k/h^2 else -k/(l*r))*y+
      (if pos then -2*k/h else k*(l+r)/(l*r)) := by
  have hy := hl.trans_le hly
  have hr := hy.trans_le hyr
  cases pos
  · simp only [signVal,Bool.false_eq_true,ite_false,Rat.cast_neg,Rat.cast_one]
    field_simp
    nlinarith only [mul_nonneg hk (mul_nonneg (sub_nonneg.mpr hly) (sub_nonneg.mpr hyr))]
  · simp only [signVal,ite_true,Rat.cast_one]
    field_simp
    nlinarith only [mul_nonneg hk (sq_nonneg (h-y))]

/-- A logarithmic tangent, a supporting line to the power, and an affine
majorant for the inverse give a verified bound on an entire radial strip. -/
theorem leaf_sound (p : Profile) (pos : Bool) (I : Interval) (t : Tangents)
    (hOK : leafOK p pos I t) {a y : ℝ} (ha : p.mark.Contains a) (hy : I.Contains y) :
    let g : ℝ := signVal pos
    Real.log y-(p.k:ℝ)*(g/y)+(p.d:ℝ)*(a-g*y)-(p.L:ℝ)*|g*y-a|^((p.num:ℝ)/p.den) ≤ (p.C:ℝ) := by
  intro g
  obtain ⟨hd,hpd,hk,hL,hl,hr,hh,hlog,hcap⟩ := of_decide_eq_true hOK
  let H : ℝ := t.atLog
  let E : ℝ := (p.num:ℝ)/p.den
  let S : ℚ := p.d-p.L*((p.num:ℚ)/p.den)*t.root^(p.num-p.den)*signVal t.sign
  let U : ℚ := if pos then p.k/t.atLog^2 else -p.k/(I.lo*I.hi)
  let W : ℚ := if pos then -2*p.k/t.atLog else p.k*(I.lo+I.hi)/(I.lo*I.hi)
  have hH : 0<H := by dsimp [H]; exact_mod_cast hh
  have hl' : 0<(I.lo:ℝ) := by exact_mod_cast hl
  have hL' : 0≤(p.L:ℝ) := by exact_mod_cast hL
  have hy' := hl'.trans_le hy.1
  have logH : Real.log H≤(t.logCap:ℝ) := logUpper_sound hlog hH le_rfl
  have logY := Real.log_le_sub_one_of_pos (div_pos hy' hH)
  rw [Real.log_div hy'.ne' hH.ne'] at logY
  have pow := signed_tangent hd hpd (show 0<(t.root:ℝ) by exact_mod_cast hr)
    (a-g*y) (signVal t.sign:ℝ) (by cases t.sign <;> norm_num [signVal])
  rw [abs_sub_comm] at pow
  have hrec := reciprocal_upper pos (show 0≤(p.k:ℝ) by exact_mod_cast hk) hl' hy.1 hy.2 hH
  have rec' : -(p.k:ℝ)*(g/y) ≤ (U:ℝ)*y+(W:ℝ) := by
    cases pos <;> simpa only [U,W,H,g,ite_true,ite_false,Bool.false_eq_true,
      Rat.cast_div,Rat.cast_pow,Rat.cast_mul,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_add] using hrec
  have aCap := affine_bound S p.mark ha
  have yCap := affine_bound (1/t.atLog+U-signVal pos*S) I hy
  have cap := (Rat.cast_le (K:=ℝ)).mpr hcap
  change (((t.logCap-1+W+p.L*((p.num:ℚ)/p.den-1)*t.root^p.num+
    affineCap S p.mark+affineCap (1/t.atLog+U-signVal pos*S) I):ℚ):ℝ)≤_ at cap
  push_cast only [Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_natCast,Rat.cast_mul,
    Rat.cast_one,Rat.cast_pow] at yCap cap
  have sEq : (S:ℝ) = (p.d:ℝ)-(p.L:ℝ)*((p.num:ℝ)/p.den)*(t.root:ℝ)^(p.num-p.den)*(signVal t.sign:ℝ) := by
    dsimp [S]; push_cast; rfl
  rw [sEq] at aCap yCap
  change _ ≤ (p.C:ℝ)
  dsimp only [H] at logY logH
  dsimp only [g] at *
  have hsum := add_le_add (add_le_add (add_le_add logY logH) rec')
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pow hL') aCap) (add_le_add yCap cap))
  simp only [div_eq_mul_inv] at hsum ⊢
  linarith only [hsum]

inductive Certificate where
  | terminal (w : Tangents)
  | split (lo hi : Certificate)

def Certificate.accepts (p : Profile) (pos : Bool) : Certificate → Interval → Bool
  | .terminal w,I => leafOK p pos I w
  | .split lo hi,I => lo.accepts p pos I.left && hi.accepts p pos I.right

theorem Certificate.sound {p : Profile} {pos : Bool} (c : Certificate) (I : Interval)
    (h : c.accepts p pos I) {a y : ℝ} (ha : p.mark.Contains a) (hy : I.Contains y) :
    let g : ℝ := signVal pos
    Real.log y-(p.k:ℝ)*(g/y)+(p.d:ℝ)*(a-g*y)-(p.L:ℝ)*|g*y-a|^((p.num:ℝ)/p.den) ≤ (p.C:ℝ) := by
  induction c generalizing I with
  | terminal w => exact leaf_sound p pos I w h ha hy
  | split l r il ir =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    rcases Interval.cover hy with bl | br
    · exact il _ hl bl
    · exact ir _ hr br

end Borcea.FiniteExclusions.OrdinaryRays
