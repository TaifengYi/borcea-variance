import Borcea.QuarticEndpoint
import Borcea.QuarticChecker

/-! Exact non-disk leaves for the normalized quartic cover. -/
namespace Borcea.QuarticEndpoint

open Borcea.FiniteCells
open scoped ComplexConjugate

inductive Filter
  | outside | localSquare | product | schur
  deriving DecidableEq, Inhabited

def dBox (d : Cell) :=
  I.scale (I.pt 2) (I.cmul (I.cmul (I.cadd oneBox (bBox d)) (I.cadd oneBox (cBox d)))
    (I.cadd (bBox d) (cBox d)))
def eBox (d : Cell) := I.csub (I.scale (I.pt 3) (I.csq (αBox d))) (kBox d)
def deltaBox (d : Cell) :=
  I.sub (I.normSq (dBox d)) (I.mul (I.sq (tBox d)) (tBox d))
def eOneBox (d : Cell) :=
  I.scale (tBox d) (I.csub (I.scale (I.pt 3) (I.cmul (I.conj (dBox d)) (αBox d)))
    (I.scale (tBox d) (I.conj (eBox d))))
def deltaOneBox (d : Cell) := I.sub (I.sq (deltaBox d)) (I.normSq (eOneBox d))
def nearBox (d : Cell) := I.csub (bBox d) (I.ofRat 0 1)

def filterCheck (d : Cell) : Filter → Bool
  | .outside => decide (1 < (I.normSq (bBox d)).lo ∨ 1 < (I.normSq (cBox d)).lo ∨
      (I.sq d.r).hi < (I.sq d.m).lo)
  | .localSquare => decide ((I.normSq (nearBox d)).hi ≤ (1/512)^2 ∧
      (I.normSq (cBox d)).hi ≤ (1/2048)^2)
  | .product => decide ((deltaBox d).hi ≤ 0)
  | .schur => decide ((deltaOneBox d).hi ≤ 0)

private lemma schur_boxes {d : Cell} {b c : ℂ} (hd : CellBox d b c) :
    let α := 1+b+c
    let T := 1+b.im^2+b.re^2/2
    let D := 2*(1+b)*(1+c)*(b+c)
    let E := 3*α^2-(1+b^2+c^2)
    let δ := ‖D‖^2-T^3
    let E₁ : ℂ := T*(3*conj D*α-T*conj E)
    (deltaBox d).Contains δ ∧ (deltaOneBox d).Contains (δ^2-‖E₁‖^2) := by
  let α := 1+b+c
  let T := 1+b.im^2+b.re^2/2
  let D := 2*(1+b)*(1+c)*(b+c)
  let E := 3*α^2-(1+b^2+c^2)
  let δ := ‖D‖^2-T^3
  have ⟨ha,hk,_,ht⟩ := boxes_mem hd
  have hb : (bBox d).Contains b := ⟨hd.1,hd.2.1⟩
  have hc : (cBox d).Contains c := ⟨hd.2.2.1,hd.2.2.2⟩
  have h1 : oneBox.Contains 1 := by simpa [oneBox] using I.real_mem (I.pt_mem 1)
  have h2 : (I.pt 2).Contains (2:ℝ) := by simpa using I.pt_mem 2
  have h3 : (I.pt 3).Contains (3:ℝ) := by simpa using I.pt_mem 3
  have hD : (dBox d).Contains D := by
    simpa only [dBox,D,mul_assoc,Complex.ofReal_ofNat] using
      I.scale_mem h2 (I.cmul_mem (I.cmul_mem (I.cadd_mem h1 hb) (I.cadd_mem h1 hc)) (I.cadd_mem hb hc))
  have hE : (eBox d).Contains E := by
    simpa only [eBox,E,α,Complex.ofReal_ofNat] using I.csub_mem (I.scale_mem h3 (I.csq_mem ha)) hk
  have hδ : (deltaBox d).Contains δ := by
    simpa only [deltaBox,δ,T,pow_succ, pow_zero,one_mul] using
      I.sub_mem (I.normSq_mem hD) (I.mul_mem (I.sq_mem ht) ht)
  have he₁ : (eOneBox d).Contains ((T:ℂ)*(3*conj D*α-T*conj E)) := by
    simpa only [eOneBox,α,T,Complex.ofReal_ofNat,mul_assoc] using
      I.scale_mem ht (I.csub_mem (I.scale_mem h3 (I.cmul_mem (I.conj_mem hD) ha))
        (I.scale_mem ht (I.conj_mem hE)))
  exact ⟨hδ,I.sub_mem (I.sq_mem hδ) (I.normSq_mem he₁)⟩

theorem filterCheck_sound (d : Cell) (f : Filter) {b c : ℂ}
    (hd : CellBox d b c) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hy : |c.im| ≤ b.im)
    (hcheck : filterCheck d f = true) : DiskConclusion b c := by
  have hbb : (bBox d).Contains b := ⟨hd.1,hd.2.1⟩
  have hcc : (cBox d).Contains c := ⟨hd.2.2.1,hd.2.2.2⟩
  cases f with
  | outside =>
    exfalso
    simp only [filterCheck,decide_eq_true_eq] at hcheck
    rcases hcheck with h | h | h
    · have h' : 1 < ((I.normSq (bBox d)).lo:ℝ) := by exact_mod_cast h
      nlinarith only [h',(I.normSq_mem hbb).1,pow_le_pow_left₀ (norm_nonneg _) hb 2]
    · have h' : 1 < ((I.normSq (cBox d)).lo:ℝ) := by exact_mod_cast h
      nlinarith only [h',(I.normSq_mem hcc).1,pow_le_pow_left₀ (norm_nonneg _) hc 2]
    · have h' : ((I.sq d.r).hi:ℝ) < ((I.sq d.m).lo:ℝ) := by exact_mod_cast h
      have H := pow_le_pow_left₀ (abs_nonneg c.im) hy 2
      rw [sq_abs] at H
      have hcl : ((I.sq d.m).lo:ℝ) ≤ c.im^2 := (I.sq_mem hd.2.2.2).1
      have hbu : b.im^2 ≤ ((I.sq d.r).hi:ℝ) := (I.sq_mem hd.2.1).2
      exact (not_le_of_gt h') ((hcl.trans H).trans hbu)
  | localSquare =>
    simp only [filterCheck,decide_eq_true_eq] at hcheck
    have hi : (I.ofRat 0 1).Contains Complex.I := by
      simpa [I.ofRat,I.CBox.Contains] using I.ofRat_mem 0 1
    have h1 : ((I.normSq (nearBox d)).hi:ℝ) ≤ (1/512:ℝ)^2 := by
      calc
        _ ≤ (((1/512 : ℚ)^2:ℚ):ℝ) := Rat.cast_le.mpr hcheck.1
        _ = _ := by norm_num
    have h2 : ((I.normSq (cBox d)).hi:ℝ) ≤ (1/2048:ℝ)^2 := by
      calc
        _ ≤ (((1/2048 : ℚ)^2:ℚ):ℝ) := Rat.cast_le.mpr hcheck.2
        _ = _ := by norm_num
    exact near_square hb ((sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1/512)).mp
      ((I.normSq_mem (I.csub_mem hbb hi)).2.trans h1))
      ((sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1/2048)).mp ((I.normSq_mem hcc).2.trans h2))
  | product =>
    by_contra h
    have hpos := (schur_of_disk_failure b c h).1
    have h' : ((deltaBox d).hi:ℝ) ≤ 0 := by exact_mod_cast of_decide_eq_true hcheck
    exact (not_lt_of_ge ((schur_boxes hd).1.2.trans h')) hpos
  | schur =>
    by_contra h
    have hpos := (schur_of_disk_failure b c h).2
    have h' : ((deltaOneBox d).hi:ℝ) ≤ 0 := by exact_mod_cast of_decide_eq_true hcheck
    exact (not_lt_of_ge ((schur_boxes hd).2.2.trans h')) hpos

end Borcea.QuarticEndpoint
