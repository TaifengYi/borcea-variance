import Borcea.EndpointMiddleScaledIntegral
import Borcea.EndpointOuterAngularFloor
import Borcea.EndpointOuterTwoFloor

namespace Borcea.ScaledDrift
open BorceaVariance

/-- Real inequalities used to transfer the rational time panels to
a normalized marked polynomial. Here g = R / X and j = J / X². -/
structure Stats (N a X g j : ℝ) : Prop where
  ap : 0<a
  xp : 0<X
  gp : 0≤g
  jp : 0≤j
  floor : N≤(1+a)^2*X^2
  drift : N≤100*g*X
  two : 2≤a → N≤a*X^2+(5/2*a-1)*g*X
  angular : 3≤a → N+outerAngularCoefficient a*j*X^2≤a*X^2+(2*a-1)*g*X
  imag : a*j*X≤2*(1+a)*g
  scale : 3*j≤1+a
  slack : ∀ c d : ℝ, 0<c → c≤1 → a*c≤1 → 0≤d →
    a*d<(1-c)*(1-a*c) → g*X≤N*d → N*c^2≤X^2

def lowerCoef (l : ℚ) := if 4≤l then l-1 else (l+2)/3

def RootOK (N l A G j L c : ℚ) : Prop :=
  (1+A)^2*L^2≤N ∨ 100*G*L≤N ∨
  (2≤l ∧ A*L^2+(5/2*A-1)*G*L≤N) ∨
  (3≤l ∧
          0≤A-lowerCoef l*j ∧ (A-lowerCoef l*j)*L^2+(2*A-1)*G*L≤N) ∨
  (0<c ∧ c≤1 ∧ A*c≤1 ∧ A*(G*L/N)<(1-c)*(1-A*c) ∧ L^2≤N*c^2)

instance (N l A G j L c : ℚ) : Decidable (RootOK N l A G j L c) := by
  unfold RootOK; infer_instance

theorem root_from_stats {N a X g j : ℝ} (s : Stats N a X g j)
    {n l A G j₀ L c : ℚ} (hn : (n:ℝ)=N) (np : 0<N)
    (al : (l:ℝ)≤a) (au : a≤(A:ℝ)) (gu : g≤(G:ℝ)) (jl : (j₀:ℝ)≤j)
    (j0 : 0≤(j₀:ℝ)) (Lp : 0<(L:ℝ)) (cert : RootOK n l A G j₀ L c) : (L:ℝ)≤X := by
  by_contra! xL
  have pA := s.ap.le.trans au
  have pG := s.gp.trans gu
  have xs := pow_lt_pow_left₀ xL s.xp.le (by decide : 2≠0)
  have gX := mul_le_mul gu xL.le s.xp.le pG
  rcases cert with hb | hd | ⟨ha,ht⟩ | ⟨ha,ht⟩ | ⟨c0,c1,ac,hp,hs⟩
  · have H : (1+(A:ℝ))^2*(L:ℝ)^2≤N := by rw [←hn];exact_mod_cast hb
    have K := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith only [s.ap] : 0≤1+a)
      (by linarith only [au] : 1+a≤1+(A:ℝ)) 2) (sq_nonneg X)
    linarith only [s.floor,H,K,mul_lt_mul_of_pos_left xs (by positivity : 0<(1+(A:ℝ))^2)]
  · have H : 100*(G:ℝ)*L≤N := by rw [←hn];exact_mod_cast hd
    have gp : 0<(G:ℝ) := by
      by_contra! hh
      nlinarith only [s.drift,np,mul_nonpos_of_nonpos_of_nonneg (gu.trans hh) s.xp.le]
    nlinarith only [H,s.drift,mul_le_mul_of_nonneg_right gu s.xp.le,mul_lt_mul_of_pos_left xL gp]
  · have h2 : (2:ℝ)≤l := by exact_mod_cast ha
    have H : (A:ℝ)*L^2+(5/2*(A:ℝ)-1)*G*L≤N := by rw [←hn]; simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat] using ((Rat.cast_le (K:=ℝ)).mpr ht)
    have k : 0≤5/2*(A:ℝ)-1 := by linarith only [au,al,h2]
    nlinarith only [s.two (h2.trans al),H,mul_le_mul_of_nonneg_right au (sq_nonneg X),
      mul_lt_mul_of_pos_left xs (s.ap.trans_le au),mul_le_mul_of_nonneg_left gX k,
      mul_le_mul_of_nonneg_right au (mul_nonneg s.gp s.xp.le)]
  · have h3 : (3:ℝ)≤l := by exact_mod_cast ha
    let C : ℚ := if 4≤l then l-1 else (l+2)/3
    change 0≤A-C*j₀ ∧ (A-C*j₀)*L^2+(2*A-1)*G*L≤n at ht
    have K : 0≤(A:ℝ)-(C:ℝ)*j₀ := by exact_mod_cast ht.1
    have H : ((A:ℝ)-(C:ℝ)*j₀)*L^2+(2*(A:ℝ)-1)*G*L≤N := by rw [←hn];exact_mod_cast ht.2
    have cpos : 0≤(C:ℝ) := by dsimp [C];split_ifs <;> push_cast <;> linarith only [h3]
    have coeff : (C:ℝ)≤outerAngularCoefficient a := by
      unfold outerAngularCoefficient
      dsimp only [C]
      split_ifs with hh hh' hh' <;> push_cast
      all_goals first | linarith only [al,h3,hh',show (4:ℝ)≤l by exact_mod_cast hh] | linarith only [al,h3,hh,hh'] | linarith only [al,h3,hh] | linarith only [al,h3]
    have cJ := mul_le_mul coeff jl j0 (cpos.trans coeff)
    have gp : 0<(G:ℝ) := by
      by_contra! hh
      nlinarith only [s.drift,np,mul_nonpos_of_nonpos_of_nonneg (gu.trans hh) s.xp.le]
    have gstrict : g*X<(G:ℝ)*L := (mul_le_mul_of_nonneg_right gu s.xp.le).trans_lt (mul_lt_mul_of_pos_left xL gp)
    nlinarith only [H,s.angular (h3.trans al),mul_le_mul_of_nonneg_right cJ (sq_nonneg X),
      mul_le_mul_of_nonneg_right au (sq_nonneg X),mul_le_mul_of_nonneg_right au (mul_nonneg s.gp s.xp.le),
      mul_le_mul_of_nonneg_left xs.le K,mul_lt_mul_of_pos_left gstrict (by linarith only [h3,al,au] : 0<2*(A:ℝ)-1)]
  · have c0' : 0<(c:ℝ) := by exact_mod_cast c0
    have c1' : (c:ℝ)≤1 := by exact_mod_cast c1
    have ac' : (A:ℝ)*c≤1 := by exact_mod_cast ac
    have P : (A:ℝ)*((G:ℝ)*L/N)<(1-(c:ℝ))*(1-(A:ℝ)*c) := by rw [←hn];exact_mod_cast hp
    have sz : (L:ℝ)^2≤N*(c:ℝ)^2 := by rw [←hn];exact_mod_cast hs
    have ac0 := mul_le_mul_of_nonneg_right au c0'.le
    let d := (G:ℝ)*L/N
    have d0 : 0≤d := by dsimp [d];positivity
    have H := s.slack c d c0' c1' (ac0.trans ac') d0
      ((mul_le_mul_of_nonneg_right au d0).trans_lt (P.trans_le (mul_le_mul_of_nonneg_left
        (sub_le_sub_left ac0 1) (sub_nonneg.mpr c1'))))
      (by dsimp [d];rw [mul_comm N,div_mul_cancel₀ _ np.ne']; exact gX)
    linarith only [sz,H,xs]

def ImagOK (l A j₁ : ℚ) (b : Box) : Prop :=
  j₁≤b.imag ∨ (1+A)/3≤b.imag ∨
    (0<l ∧ 0≤b.imag ∧ 2*(1+l)*b.hi≤b.imag*l*b.root)

instance (l A j₁ : ℚ) (b : Box) : Decidable (ImagOK l A j₁ b) := by
  unfold ImagOK; infer_instance

theorem imag_from_stats {N a X g j : ℝ} (s : Stats N a X g j)
    {l A j₁ : ℚ} (b : Box) (al : (l:ℝ)≤a) (au : a≤(A:ℝ)) (gu : g≤(b.hi:ℝ)) (ju : j≤(j₁:ℝ))
    (L : (b.root:ℝ)≤X) (cert : ImagOK l A j₁ b) : j≤(b.imag:ℝ) := by
  rcases cert with jh | sc | ⟨lp,cp,h⟩
  · exact ju.trans (by exact_mod_cast jh)
  · have H : (1+(A:ℝ))/3≤b.imag := by exact_mod_cast sc
    linarith only [H,au,s.scale]
  · have lp' : 0<(l:ℝ) := by exact_mod_cast lp
    have cp' : 0≤(b.imag:ℝ) := by exact_mod_cast cp
    have H : 2*(1+(l:ℝ))*(b.hi:ℝ)≤(b.imag:ℝ)*l*b.root := by exact_mod_cast h
    have HA := mul_le_mul_of_nonneg_right al (s.gp.trans gu)
    have HB := mul_le_mul_of_nonneg_right gu (by linarith only [s.ap] : 0≤1+a)
    have HL := mul_le_mul_of_nonneg_left L (mul_nonneg cp' lp'.le)
    by_contra! bad
    have bs := mul_lt_mul_of_pos_right bad (mul_pos (mul_pos s.ap lp') s.xp)
    nlinarith only [bs,mul_le_mul_of_nonneg_left s.imag lp'.le,
      mul_le_mul_of_nonneg_left HB lp'.le,HA,mul_le_mul_of_nonneg_left H s.ap.le,
      mul_le_mul_of_nonneg_left HL s.ap.le]

end Borcea.ScaledDrift
