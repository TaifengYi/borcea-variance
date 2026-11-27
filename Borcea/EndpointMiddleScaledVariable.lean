import Borcea.EndpointVariableRadiusFloor
import Borcea.EndpointMiddleScaledGeometry

namespace Borcea.ScaledDrift
open BorceaVariance

def VariableFloor (N a X g : ℝ) : Prop :=
  ∀ γ : ℝ, 1<a → 1≤γ → a+1≤γ*a*(a-1) → N≤a*X^2+((γ+1)*a-1)*g*X

def slope (l A : ℚ) := max 1 ((A+1)/(l*(l-1)))

def VariableOK (N l A G L : ℚ) : Prop :=
  1<l ∧ 1≤slope l A ∧ A+1≤slope l A*l*(l-1) ∧
  A*L^2+((slope l A+1)*A-1)*G*L≤N

instance (N l A G L : ℚ) : Decidable (VariableOK N l A G L) := by unfold VariableOK;infer_instance

theorem variable_root {N a X g j : ℝ} (s : Stats N a X g j) (v : VariableFloor N a X g)
    {n l A G L : ℚ} (hn : (n:ℝ)=N) (al : (l:ℝ)≤a) (au : a≤(A:ℝ)) (gu : g≤(G:ℝ))
    (cert : VariableOK n l A G L) : (L:ℝ)≤X := by
  obtain ⟨hl,hγ,P,H⟩ := cert
  let k : ℝ := (slope l A:ℝ)
  have l0 : 1<(l:ℝ) := by exact_mod_cast hl
  have kp : 1≤k := by dsimp only [k];exact_mod_cast hγ
  have p : (A:ℝ)+1≤k*l*((l:ℝ)-1) := by dsimp only [k];exact_mod_cast P
  have h : (A:ℝ)*L^2+((k+1)*(A:ℝ)-1)*G*L≤N := by rw [←hn];dsimp only [k];exact_mod_cast H
  have ka := mul_le_mul_of_nonneg_left (mul_le_mul al (sub_le_sub_right al 1)
    (by linarith only [l0]) s.ap.le) (show 0≤k by linarith only [kp])
  have phys := v k (l0.trans_le al) kp (by nlinarith only [p,ka,au])
  by_contra! xL
  have xs := pow_lt_pow_left₀ xL s.xp.le (by decide : 2≠0)
  have gX := mul_le_mul gu xL.le s.xp.le (s.gp.trans gu)
  have kA : 0≤(k+1)*(A:ℝ)-1 := by
    nlinarith only [mul_le_mul kp (show 1≤(A:ℝ) by linarith only [l0,al,au]) zero_le_one
      (by linarith only [kp] : 0≤k),l0,al,au]
  nlinarith only [h,phys,mul_le_mul_of_nonneg_right au (sq_nonneg X),mul_lt_mul_of_pos_left xs (s.ap.trans_le au),
    mul_le_mul_of_nonneg_left gX kA,mul_le_mul_of_nonneg_right au
      (mul_nonneg (show 0≤k+1 by linarith only [kp]) (mul_nonneg s.gp s.xp.le))]
end Borcea.ScaledDrift
