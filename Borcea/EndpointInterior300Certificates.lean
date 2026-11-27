import Borcea.EndpointInterior300Prices
import Borcea.EndpointInterior300Sector
import Borcea.EndpointInterior300Moments

namespace Borcea.ScaledDrift.Interior300
open BorceaVariance

def jointOK (l A G j c L : ℚ) : Prop :=
  0≤l ∧ 0≤G ∧ 0≤j ∧ 0≤c ∧ 0≤L ∧ L^2≤299*c^2 ∧ 2*A*c≤1+l ∧
  2*(l+l^2/(2*(1+l))*j)*c≤1+A+A*G/(1729/100) ∧
  (1+A+A*G/(1729/100))*c<1+(l+l^2/(2*(1+l))*j)*c^2

instance (l A G j c L : ℚ) : Decidable (jointOK l A G j c L) := by unfold jointOK;infer_instance

theorem jointOK_sound {l A G j₀ c L : ℚ} (test : jointOK l A G j₀ c L)
    {a X g j : ℝ} (joint : JointFloor a X g j)
    (al : (l:ℝ)≤a) (au : a≤(A:ℝ)) (gu : g≤(G:ℝ)) (ju : (j₀:ℝ)≤j) : (L:ℝ)≤X := by
  rcases test with ⟨lp,Gp,jp,cp,Lp,LL,m₁,m₂,m₃⟩
  apply joint l A G j₀ c L (by exact_mod_cast lp) al au gu (by exact_mod_cast Gp) (by exact_mod_cast jp)
    ju (by exact_mod_cast cp) (by exact_mod_cast Lp) (by exact_mod_cast LL) (by exact_mod_cast m₁)
  · simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using (Rat.cast_le (K:=ℝ)).mpr m₂
  · simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using (Rat.cast_lt (K:=ℝ)).mpr m₃

def GaussOK (g C Z v d b T : ℚ) : Prop :=
  0≤Z ∧ Z≤85/100 ∧
    (C≤23/100 ∨ (C≤2/5 ∧ 5/2*C≤g) ∨ (C<1/2 ∧ 5/4≤g) ∨
     (1/3≤g ∧ 0≤C ∧ C<1/2 ∧ 0≤v ∧ C≤v^2*(1-C) ∧
      1/12≤d ∧ 11/20*d≤1 ∧ 11/20*v≤1 ∧ (1-11/20*d)*v≤11/20+d ∧
      0<b ∧ (b-g)^2≤1-2*C ∧ 0<T ∧ T*d≤g ∧
      1+33/20*(3/b^2+6/b^4)≤(1-Z)*T^2+Z*T^2/(1+T)))

instance (g C Z v d b T : ℚ) : Decidable (GaussOK g C Z v d b T) := by unfold GaussOK;infer_instance

theorem gaussOK_sound (M Q : ℂ) {W : ℝ} {g C Z v d b T : ℚ} (test : GaussOK g C Z v d b T)
    (wp : 0<W) (hr : 0≤M.re) (gb : (g:ℝ)*Real.sqrt W≤M.re)
    (cq : (1-2*(C:ℝ))*W≤Q.re) (cn : ‖Q‖≤W) :
    (Z:ℝ)≤(Real.sqrt W+‖M‖)*‖markedGaussianAdjoint M Q 0‖ := by
  rcases test with ⟨zp,zu,e|⟨a,k⟩|⟨a,k⟩|h⟩
  all_goals
    apply markedGaussianAdjoint_lower_of_cell M Q wp hr gb cq cn (by exact_mod_cast zp)
      (by simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr zu)
  · exact Or.inl (by simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr e)
  · refine Or.inr (Or.inl ⟨?_,?_⟩) <;>
      first | (simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr a)
            | (simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr k)
  · refine Or.inr (Or.inr (Or.inl ⟨?_,?_⟩))
    · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using (Rat.cast_lt (K:=ℝ)).mpr a
    · simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr k
  · refine Or.inr (Or.inr (Or.inr ⟨v,d,b,T,?_⟩))
    rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄⟩
    repeat' apply And.intro
    · simpa only [Rat.cast_pow,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (Rat.cast_le (K:=ℝ)).mpr h₁
    · simpa only [Rat.cast_pow,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (Rat.cast_le (K:=ℝ)).mpr h₂
    · simpa only [Rat.cast_pow,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (Rat.cast_lt (K:=ℝ)).mpr h₃
    · simpa only [Rat.cast_pow,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (Rat.cast_le (K:=ℝ)).mpr h₄
    · simpa only [Rat.cast_pow,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (Rat.cast_le (K:=ℝ)).mpr h₅
    · simpa only [Rat.cast_pow,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (Rat.cast_le (K:=ℝ)).mpr h₆
    · simpa only [Rat.cast_pow,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (Rat.cast_le (K:=ℝ)).mpr h₇
    · simpa only [Rat.cast_pow,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (Rat.cast_le (K:=ℝ)).mpr h₈
    · simpa only [Rat.cast_pow,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (Rat.cast_le (K:=ℝ)).mpr h₉
    · simpa only [Rat.cast_pow,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (Rat.cast_lt (K:=ℝ)).mpr h₁₀
    · simpa only [Rat.cast_pow,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (Rat.cast_le (K:=ℝ)).mpr h₁₁
    · simpa only [Rat.cast_pow,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (Rat.cast_lt (K:=ℝ)).mpr h₁₂
    · simpa only [Rat.cast_pow,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (Rat.cast_le (K:=ℝ)).mpr h₁₃
    · simpa only [Rat.cast_pow,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (Rat.cast_le (K:=ℝ)).mpr h₁₄

end Borcea.ScaledDrift.Interior300
