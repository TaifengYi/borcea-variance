import Borcea.QuarticIntervals
import Borcea.QuarticDisks

namespace Borcea.QuarticEndpoint

open Borcea.FiniteCells

def CellBox (d : Cell) (b c : ℂ) := d.Contains b.re b.im c.re c.im

def bBox (d : Cell) : I.CBox := ⟨d.a,d.r⟩
def cBox (d : Cell) : I.CBox := ⟨d.s,d.m⟩
def oneBox := I.real (I.pt 1)
def αBox (d : Cell) := I.cadd (I.cadd oneBox (bBox d)) (cBox d)
def kBox (d : Cell) := I.cadd (I.cadd oneBox (I.csq (bBox d))) (I.csq (cBox d))
def hBox (d : Cell) := I.scale (I.pt 2) (I.cmul (bBox d) (cBox d))
def tBox (d : Cell) := I.add (I.add (I.pt 1) (I.sq d.r)) (I.mul (I.pt (1/2)) (I.sq d.a))

theorem boxes_mem {d : Cell} {b c : ℂ} (hd : CellBox d b c) :
    (αBox d).Contains (1+b+c) ∧ (kBox d).Contains (1+b^2+c^2) ∧
    (hBox d).Contains (2*b*c) ∧ (tBox d).Contains (1+b.im^2+b.re^2/2) := by
  have hb : (bBox d).Contains b := ⟨hd.1,hd.2.1⟩
  have hc : (cBox d).Contains c := ⟨hd.2.2.1,hd.2.2.2⟩
  have h1 : oneBox.Contains 1 := by simpa [oneBox] using I.real_mem (I.pt_mem 1)
  refine ⟨I.cadd_mem (I.cadd_mem h1 hb) hc,I.cadd_mem (I.cadd_mem h1 (I.csq_mem hb)) (I.csq_mem hc),?_,?_⟩
  · simpa [hBox,mul_assoc] using I.scale_mem (I.pt_mem 2) (I.cmul_mem hb hc)
  · simpa [tBox,bBox,div_eq_inv_mul] using I.add_mem (I.add_mem (I.pt_mem 1) (I.sq_mem hb.2))
      (I.mul_mem (I.pt_mem (1/2)) (I.sq_mem hb.1))

structure DiskWitness where
  re : ℚ
  im : ℚ
  radius : ℚ
  deriving Inhabited, DecidableEq

def rootCenter (d : DiskWitness) := I.ofRat d.re d.im
def center (d : DiskWitness) : ℂ := ⟨d.re,d.im⟩
def distBox (d : Cell) (w : DiskWitness) := I.mag (I.csub (αBox d) (rootCenter w))
def errBox (d : Cell) (w : DiskWitness) :=
  let z := rootCenter w
  I.mag (I.csub (I.csub (I.cmul (I.csq z) z) (I.cmul (kBox d) z)) (hBox d))
def slopeBox (d : Cell) (w : DiskWitness) :=
  I.mag (I.csub (I.scale (I.pt 3) (I.csq (rootCenter w))) (kBox d))
def quadBox (w : DiskWitness) := I.mag (rootCenter w)

/-- An exact rational check of containment and Taylor dominance. -/
def diskCheck (d : Cell) (w : DiskWitness) : Bool :=
  let r := w.radius
  let e := (errBox d w).hi
  let L := slopeBox d w
  let Q := quadBox w
  decide (0<r ∧ ((distBox d w).hi+r)^2 ≤ (tBox d).lo ∧
   (e+3*Q.hi*r^2+r^3 ≤ L.lo*r ∨ e+L.hi*r+r^3 ≤ 3*Q.lo*r^2 ∨
    e+L.hi*r+3*Q.hi*r^2 ≤ r^3))

def DiskConclusion (b c : ℂ) :=
  ∃ v : ℂ, v^3-(1+b^2+c^2)*v-2*b*c=0 ∧ ‖1+b+c-v‖^2 ≤ 1+b.im^2+b.re^2/2

theorem diskCheck_sound (d : Cell) (w : DiskWitness) {b c : ℂ}
    (hd : CellBox d b c) (h : diskCheck d w = true) : DiskConclusion b c := by
  have ⟨ha,hk,hh,ht⟩ := boxes_mem hd
  let z := center w
  let K := 1+b^2+c^2
  let H := 2*b*c
  let α := 1+b+c
  let r : ℝ := w.radius
  have hz : (rootCenter w).Contains z := I.ofRat_mem _ _
  have hdist : (distBox d w).Contains ‖α-z‖ := I.mag_mem (I.csub_mem ha hz)
  have herr : (errBox d w).Contains ‖z^3-K*z-H‖ := by
    rw [pow_succ]
    exact I.mag_mem (I.csub_mem (I.csub_mem (I.cmul_mem (I.csq_mem hz) hz) (I.cmul_mem hk hz)) hh)
  have hslope : (slopeBox d w).Contains ‖3*z^2-K‖ := by
    simpa [slopeBox] using I.mag_mem (I.csub_mem (I.scale_mem (I.pt_mem 3) (I.csq_mem hz)) hk)
  have hquad : (quadBox w).Contains ‖z‖ := I.mag_mem hz
  simp only [diskCheck, decide_eq_true_eq] at h
  have hr : 0<r := by dsimp [r]; exact_mod_cast h.1
  apply cubic_target_of_disk K H α z r _ hr
  · have h' : (((distBox d w).hi:ℝ)+r)^2 ≤ ((tBox d).lo:ℝ) := by dsimp [r]; exact_mod_cast h.2.1
    exact (pow_le_pow_left₀ (by positivity) (add_le_add hdist.2 le_rfl) 2).trans (h'.trans ht.1)
  · dsimp only
    have hll := mul_le_mul_of_nonneg_right hslope.1 hr.le
    have hlu := mul_le_mul_of_nonneg_right hslope.2 hr.le
    have hql := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hquad.1 (by norm_num : (0:ℝ) ≤ 3)) (sq_nonneg r)
    have hqu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hquad.2 (by norm_num : (0:ℝ) ≤ 3)) (sq_nonneg r)
    rcases h.2.2 with h | h | h
    · left
      have h' : ((errBox d w).hi:ℝ)+3*((quadBox w).hi:ℝ)*r^2+r^3 ≤ ((slopeBox d w).lo:ℝ)*r := by dsimp [r]; exact_mod_cast h
      linarith only [h',hqu,hll,herr.2]
    · right; left
      have h' : ((errBox d w).hi:ℝ)+((slopeBox d w).hi:ℝ)*r+r^3 ≤ 3*((quadBox w).lo:ℝ)*r^2 := by dsimp [r]; exact_mod_cast h
      linarith only [h',hql,hlu,herr.2]
    · right; right
      have h' : ((errBox d w).hi:ℝ)+((slopeBox d w).hi:ℝ)*r+3*((quadBox w).hi:ℝ)*r^2 ≤ r^3 := by dsimp [r]; exact_mod_cast h
      linarith only [h',hqu,hlu,herr.2]

end Borcea.QuarticEndpoint
