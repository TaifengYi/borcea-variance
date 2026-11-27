import Borcea.EndpointInnerModeratePhysical

namespace Borcea.ScaledDrift.InnerModerate
open BorceaVariance Interior300 Set MeasureTheory

theorem mass_of_normalized {g C Z : ℚ} {g₀ c₀ Z₀ : ℝ}
    (hg : g₀≤(g:ℝ)) (hc : c₀≤1-2*(C:ℝ)) (hz : (Z:ℝ)≤Z₀)
    (cell : ∀ L c : ℂ, g₀≤L.re → c₀≤c.re → ‖c‖≤1 →
      Z₀ ≤ (1+‖L‖)*‖∫t : ℝ in Ioi 0, Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖) :
    Mass g C Z := by
  intro M Q W wp _ gr cq cn
  have h := angular_rescale_price M Q wp (Z:=(Z:ℝ)) (by
    let L := M/(Real.sqrt W:ℂ)
    let c := Q/(W:ℂ)
    have lg : (g:ℝ)≤L.re := by dsimp [L]; rw [Complex.div_ofReal_re,le_div_iff₀ (Real.sqrt_pos.mpr wp)];exact gr
    have cr : 1-2*(C:ℝ)≤c.re := by dsimp [c];rw [Complex.div_ofReal_re,le_div_iff₀ wp];exact cq
    have n : ‖c‖≤1 := by dsimp [c];rw [norm_div,Complex.norm_real,Real.norm_of_nonneg wp.le,div_le_one wp];exact cn
    exact hz.trans (cell L c (hg.trans lg) (hc.trans cr) n))
  simpa [markedGaussianAdjoint,markedGaussianPhase,neg_add_rev,sub_eq_add_neg,add_comm] using h

def SchurBound (l A G t : ℚ) : ℚ := 2+A^2/2+2*A*(1-9/10*t)

def RootReceipt (b : Box) (l A j c t : ℚ) : Prop :=
  RootOK 299 l A b.hi j b.root c ∨ jointOK l A b.hi j t b.root ∨ A*b.root≤6*b.lo

def ImagReceipt (b : Box) (l A j₀ j₁ : ℚ) : Prop :=
  ImagOK l A j₁ b ∨ SchurBound l A b.hi j₀≤6*b.imag ∨
  b.hi*SchurBound l A b.hi j₀≤b.imag*l*b.root

instance (b : Box) (l A j c t : ℚ) : Decidable (RootReceipt b l A j c t) := by unfold RootReceipt;infer_instance
instance (b : Box) (l A j₀ j₁ : ℚ) : Decidable (ImagReceipt b l A j₀ j₁) := by unfold ImagReceipt;infer_instance

theorem found_of_leaf {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j)
    (sch : InnerSchurStats a X g j) (b : Box) (l A jl ju c t Z : ℚ)
    (al : (l:ℝ)≤a) (au : a≤(A:ℝ)) (gl : (b.lo:ℝ)≤g) (gu : g≤(b.hi:ℝ))
    (jlo : (jl:ℝ)≤j) (jhi : j≤(ju:ℝ))
    (num : 0<l ∧ 0≤jl ∧ 0<b.root ∧ 0<b.lo ∧ b.hi≤53/10)
    (rt : RootReceipt b l A jl c t) (im : ImagReceipt b l A jl ju)
    (test : b.imag<jl ∨ Direct b l ∨ (b.imag<1/2 ∧ Mass b.lo b.imag Z ∧ Adjoint b jl l A Z)) : Found a X g j := by
  obtain ⟨hl,hj,hb,hg,hG⟩ := num
  have lp : 0<(l:ℝ) := by exact_mod_cast hl
  have jp : 0≤(jl:ℝ) := by exact_mod_cast hj
  have bp : 0<(b.root:ℝ) := by exact_mod_cast hb
  have bx : (b.root:ℝ)≤X := by
    rcases rt with p|p|p
    · exact root_from_stats s (n:=299) rfl (by norm_num) al au gu jlo jp bp p
    · exact jointOK_sound p joint al au gu jlo
    · have price : (A:ℝ)*b.root≤6*(b.lo:ℝ) := by exact_mod_cast p
      apply (mul_le_mul_iff_right₀ s.ap).mp
      nlinarith only [sch.radius, price,gl,mul_le_mul_of_nonneg_right au bp.le]
  have ij : j≤(b.imag:ℝ) := by
    have sd := sch.angular l A b.hi jl lp.le al au gu jp jlo
    rcases im with q|q|q
    · exact imag_from_stats s b al au gu jhi bx q
    · have q' : 2+(A:ℝ)^2/2+2*A*(1-9/10*(jl:ℝ))≤6*(b.imag:ℝ) := by
        simpa only [SchurBound,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_sub,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr q
      linarith only [q',sd.2]
    · have q' : (b.hi:ℝ)*(2+(A:ℝ)^2/2+2*A*(1-9/10*(jl:ℝ)))≤(b.imag:ℝ)*l*b.root := by
        simpa only [SchurBound,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_sub,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr q
      have jj := (mul_le_mul_of_nonneg_left bx (mul_nonneg s.jp lp.le)).trans (sd.1.trans q')
      exact (mul_le_mul_iff_left₀ lp).mp ((mul_le_mul_iff_left₀ bp).mp jj)
  rcases test with bad|good
  · have bad' : (b.imag:ℝ)<jl := by exact_mod_cast bad
    exact False.elim ((not_lt_of_ge (jlo.trans ij)) bad')
  exact ⟨b,jl,l,A,Z,bp,bx,by exact_mod_cast hg,gl,gu,
    by simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hG,jp,jlo,ij,lp.le,al,au,good⟩

end Borcea.ScaledDrift.InnerModerate
