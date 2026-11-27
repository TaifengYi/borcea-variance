import Borcea.EndpointOuterPadeGrid

namespace Borcea.MidPade
open OuterPade

/-- Enlarge the mass interval for the signed curvature estimate. This
ensures its drift floor uses only the determinant and angular inequalities. -/
def profile (b : Box) : Box := { b with ku := max b.ku (1+b.jl*b.kl/2) }

def direct (b : Box) (v : Constants) : ℚ :=
  b.ku*(∑j∈Finset.range 130,area 1 j*step (profile b) v j)+b.au*b.ku/50

def adjoint (b : Box) (v : Constants) : ℚ :=
  (23/5)*(b.ku*v.rho*(∑j∈Finset.range 130,area 2 j*step (profile b) v j)+b.au^2*b.ku/125)

def Valid (b : Box) (v : Constants) : Prop :=
  3/2≤b.al ∧ b.al≤b.au ∧ b.au≤9/4 ∧ 0≤b.kl ∧ 0≤b.jl ∧
  0<v.rho ∧ 0<v.time ∧ b.au≤299*v.rho^2 ∧ 1≤299*b.al*v.time^2 ∧
  (direct b v<89/100 ∨ b.ju≤23/100 ∧ adjoint b v<99/100)

instance (b : Box) (v : Constants) : Decidable (Valid b v) := by unfold Valid;infer_instance

def Covers (b : Box) : Prop := ∀ a k j : ℝ, Inside b a k j →
  ∃ c v, Inside c a k j ∧ Valid c v
theorem oneBox (b : Box) (v : Constants) (h : Valid b v) : Covers b :=
  fun _ _ _ inc=>⟨b,v,inc,h⟩

theorem splitK {al au kl ku jl ju : ℚ} (p : ℚ)
    (L : Covers ⟨al,au,kl,p,jl,ju⟩) (U : Covers ⟨al,au,p,ku,jl,ju⟩) :
    Covers ⟨al,au,kl,ku,jl,ju⟩ := by
  rintro a k j ⟨a0,a1,k0,k1,j0,j1⟩
  rcases le_total k (p:ℝ) with h|h
  · exact L a k j ⟨a0,a1,k0,h,j0,j1⟩
  · exact U a k j ⟨a0,a1,h,k1,j0,j1⟩

theorem splitJ {al au kl ku jl ju : ℚ} (p : ℚ)
    (L : Covers ⟨al,au,kl,ku,jl,p⟩) (U : Covers ⟨al,au,kl,ku,p,ju⟩) :
    Covers ⟨al,au,kl,ku,jl,ju⟩ := by
  rintro a k j ⟨a0,a1,k0,k1,j0,j1⟩
  rcases le_total j (p:ℝ) with h|h
  · exact L a k j ⟨a0,a1,k0,k1,j0,h⟩
  · exact U a k j ⟨a0,a1,k0,k1,h,j1⟩


theorem splitA {al au kl ku jl ju : ℚ} (p : ℚ)
    (L : Covers ⟨al,p,kl,ku,jl,ju⟩) (U : Covers ⟨p,au,kl,ku,jl,ju⟩) :
    Covers ⟨al,au,kl,ku,jl,ju⟩ := by
  rintro a k j ⟨a0,a1,k0,k1,j0,j1⟩
  rcases le_total a (p:ℝ) with h|h
  · exact L a k j ⟨a0,h,k0,k1,j0,j1⟩
  · exact U a k j ⟨h,a1,k0,k1,j0,j1⟩

end Borcea.MidPade

