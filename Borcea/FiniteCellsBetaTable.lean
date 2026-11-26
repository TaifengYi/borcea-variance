import Borcea.ExactQuadrature
import Borcea.FiniteBeta
import Borcea.FiniteCells148

/-! Each dyadic row applies one exact integral to all boxes meeting its
coefficient and coordinate bounds. All numerical inequalities are rechecked. -/
namespace Borcea.FiniteCells

structure BetaTemplate where
  H : ℚ
  A : ℚ
  S : ℚ
  R : ℚ
  X : ℚ
  K : ℚ
  C : ℚ

private def row (h a s r x k c : ℚ) : BetaTemplate :=
  ⟨h/1024,a/1024,s/1024,r/1024,x/1024,k/1024,c/1024⟩

def betaTemplates : List BetaTemplate := [
    row 56 16 1024 128 368 996 1024,
    row 32 16 1024 64 240 1008 1024,
    row 136 80 1024 512 864 954 1024,
    row 224 320 1024 768 1600 906 1024,
    row 40 48 1024 64 352 1004 1024,
    row 56 72 1024 256 480 996 1024,
    row 56 672 896 512 3152 982 958,
    row 56 16 1024 256 336 996 1024,
    row 512 256 896 1024 4784 725 958,
    row 32 48 1024 64 288 1008 1024,
    row 32 64 1024 64 320 1008 1024,
    row 56 192 1024 384 816 996 1024,
    row 512 256 1024 896 1664 725 1024,
    row 24 16 1024 64 192 1012 1024,
    row 32 8 1024 256 192 1008 1024,
    row 40 72 1024 64 400 1004 1024,
    row 56 296 1024 512 1056 996 1024,
    row 248 72 1024 768 960 892 1024,
    row 768 1024 960 1024 5120 512 992,
    row 768 1024 1024 960 2848 512 1024,
    row 24 24 1024 16 208 1012 1024,
    row 56 168 896 256 976 982 958,
    row 32 448 768 512 1376 936 887,
    row 40 176 896 256 768 982 958,
    row 96 64 896 512 880 975 958,
    row 128 128 768 1024 1520 936 887,
    row 224 320 1024 640 1952 906 1024,
    row 56 800 768 512 3760 936 887,
    row 96 2688 1024 512 5120 975 1024]

def BetaTemplate.I (t : BetaTemplate) : ℚ := weightedQuadraticIntegral t.A (-t.H-t.A) 73

def BetaTemplate.Valid (t : BetaTemplate) : Prop :=
  t.A ≠ 0 ∧ 0 ≤ t.R ∧ t.S ≤ 1 ∧ 0 ≤ t.K ∧ 0 ≤ t.C ∧ t.S ≤ t.C^2 ∧
  (t.S^6 ≤ t.K^19 ∨ 1-t.H ≤ t.K^2) ∧ 0 ≤ t.I ∧
  t.K^147+(147/148)*t.R*t.S^73+t.X^2*(147*t.C*t.I) < 1

instance betaTemplateValidDecidable (t : BetaTemplate) : Decidable t.Valid := by
  unfold BetaTemplate.Valid
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem all_beta_valid : betaTemplates.all (fun t => decide t.Valid) := by decide +kernel

theorem beta_valid (t : BetaTemplate) (h : t ∈ betaTemplates) : t.Valid :=
  of_decide_eq_true (List.all_eq_true.mp all_beta_valid t h)

def BetaTemplate.Covers (t : BetaTemplate) (c : Cell) : Prop :=
  0 ≤ c.a.lo ∧ 0 ≤ c.r.lo ∧ 0 ≤ c.s.lo ∧ c.a.hi ≤ t.X ∧ c.s.hi ≤ t.S ∧
  c.r.hi*c.m.hi ≤ t.R ∧ t.H ≤ c.box.betaH (146/147*localCap c.m.lo) ∧ t.A ≤ c.box.betaAA

instance (t : BetaTemplate) (c : Cell) : Decidable (t.Covers c) := by
  unfold BetaTemplate.Covers
  infer_instance

def betaReject (c : Cell) : Bool := betaTemplates.any (fun t => decide (t.Covers c))

end Borcea.FiniteCells

