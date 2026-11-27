import Borcea.EndpointOuterPade
import Borcea.EndpointOuterShapeMoments
import Borcea.EndpointOuterShapeCover

namespace Borcea.OuterPade
open BorceaVariance MeasureTheory Set

/-- Dimensionless Gaussian nodes. Two long cells enclose the far tail. -/
def node (j : ℕ) : ℚ := if j≤128 then j/16 else if j=129 then 12 else 64

def area (p j : ℕ) : ℚ := ((node (j+1))^(p+1)-(node j)^(p+1))/(p+1)

/-- The final cell of integration can stop anywhere between two grid
nodes. This keeps the quadrature uniform in the degree and marked radius. -/
theorem truncated_quadrature (p : ℕ) (F : ℝ→ℝ) (hc : Continuous F)
    (B : ℕ→ℚ) {T : ℝ} (ht : 0≤T) (hu : T≤64)
    (hB : ∀j<130,0≤B j) (hcell : ∀j<130,∀x:ℝ,(node j:ℝ)≤x →
      x≤(node (j+1):ℝ) → x≤T → F x≤B j) :
    (∫x in (0:ℝ)..T,x^p*F x) ≤ ((∑j∈Finset.range 130,area p j*B j:ℚ):ℝ) := by
  let y (j:ℕ) := min T (node j:ℝ)
  have order (j : ℕ) (hj : j<130) : (node j:ℝ)≤node (j+1) := by
    have tab : ∀ j : Fin 130,node j≤node (j+1:ℕ) := by decide +kernel
    exact_mod_cast tab ⟨j,hj⟩
  have non (j : ℕ) : (0:ℝ)≤node j := by unfold node;split_ifs <;> positivity
  have cont : Continuous (fun x : ℝ=>x^p*F x) := (continuous_id.pow p).mul hc
  have sum := intervalIntegral.sum_integral_adjacent_intervals (μ:=volume) (a:=y) (n:=130)
    (fun j _=>cont.intervalIntegrable (y j) (y (j+1)))
  have y0 : y 0=0 := by dsimp [y,node];simp [ht]
  have y1 : y 130=T := by norm_num [y,node];exact hu
  rw [y0,y1] at sum
  rw [←sum,Rat.cast_sum]
  apply Finset.sum_le_sum
  intro j hj
  have j130 := Finset.mem_range.mp hj
  have step := order j j130
  have B0 := Rat.cast_nonneg (K:=ℝ) |>.mpr (hB j j130)
  have A0 : (0:ℝ)≤area p j := by
    dsimp only [area];push_cast
    exact div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (non j) step _)) (by positivity)
  by_cases stop : T≤(node j:ℝ)
  · dsimp only [y]
    rw [min_eq_left stop,min_eq_left (stop.trans step),intervalIntegral.integral_same,Rat.cast_mul]
    exact mul_nonneg A0 B0
  have lj : y j=(node j:ℝ) := min_eq_right (le_of_not_ge stop)
  have uy : y (j+1)≤(node (j+1):ℝ) := min_le_right _ _
  have uyT : y (j+1)≤T := min_le_left _ _
  have lo : (node j:ℝ)≤y (j+1) := le_min (le_of_not_ge stop) step
  have up0 := (non j).trans lo
  rw [lj]
  have I := intervalIntegral.integral_mono_on (μ:=volume) lo (cont.intervalIntegrable _ _)
    (((continuous_id.pow p).mul_const (B j:ℝ)).intervalIntegrable _ _)
    (fun x hx=> mul_le_mul_of_nonneg_left (hcell j j130 x hx.1 (hx.2.trans uy) (hx.2.trans uyT))
       (pow_nonneg ((non j).trans hx.1) p))
  simp only [Pi.pow_apply,id_eq,intervalIntegral.integral_mul_const,integral_pow] at I
  apply I.trans
  rw [Rat.cast_mul];apply mul_le_mul_of_nonneg_right _ B0
  dsimp only [area];push_cast
  exact div_le_div_of_nonneg_right (sub_le_sub_right (pow_le_pow_left₀ up0 uy (p+1)) _)
    (by positivity)


structure Box where
  al : ℚ
  au : ℚ
  kl : ℚ
  ku : ℚ
  jl : ℚ
  ju : ℚ

structure Constants where
  rho : ℚ
  time : ℚ
  rootL : ℚ
  rootU : ℚ
  gauss : ℚ

def angular (b : Box) := 2+2/b.al
def outerSlope (b : Box) := if 4≤b.al then 1-1/b.al else 1/2
def drift (b : Box) := max (max (b.al/100) (b.al*(b.kl-1)))
  (max (b.jl*b.kl/angular b) ((1+outerSlope b*b.jl*b.kl-b.ku)/(2-1/b.au)))
def curve (b : Box) := 1-2*b.ju
def qPade (u : ℚ) := (7+(2/3)*u)/(14*(1+(2/3)*u))
def localCurve (c u : ℚ) := c/2-u*(1/3+u/(4*(1-u)))
def uMax (v : Constants) (h : ℚ) := min (3/2) (v.rho*h)
def timeMax (v : Constants) (h : ℚ) := min (1/4) (v.time*h)
def rate (b : Box) (v : Constants) := drift b/v.rho

def shapeStep (v : Constants) (l h : ℚ) :=
  EndpointShape.neg (l^2*qPade (uMax v h))/(1-timeMax v h)

def localRate (b : Box) (v : Constants) (l h : ℚ) :=
  let c := localCurve (curve b) (uMax v h)
  rate b v*l+min (b.kl*l^2*c) (b.ku*h^2*c)

def step (b : Box) (v : Constants) (j : ℕ) : ℚ :=
  let l := node j
  let h := node (j+1)
  let base := shapeStep v l h
  if uMax v h<9/10 ∧ 0≤localRate b v l h then
    min base (EndpointShape.neg (localRate b v l h)/(1-uMax v h))
  else base

def maxWeight (b : Box) (v : Constants) := 1+1/curve b+v.gauss
def den (b : Box) (v : Constants) (l : ℚ) :=
  rate b v/v.rootU+l*curve b*v.rootL
def weight (b : Box) (v : Constants) (l : ℚ) :=
  if 0<den b v l then min (maxWeight b v) (1+1/curve b+1/den b v l)
  else maxWeight b v

def direct (b : Box) (v : Constants) := b.ku*(∑ j∈Finset.range 130,area 1 j*step b v j)+
  b.au*b.ku*(3/1000)*EndpointShape.midLate 1
def adjoint (b : Box) (v : Constants) :=
  b.ku*v.rho*(∑ j∈Finset.range 130,area 2 j*(step b v j*weight b v (node j)))+
    b.au^2*b.ku*(3/1000)*EndpointShape.midLate 2*maxWeight b v

def AngleOK (b : Box) :=
  let r := min 1 (drift b)
  let x := 3*(1-r)-5*curve b
  x≤0 ∨ x^2≤16*r*(2-r)

def AngularOK (b : Box) (v : Constants) : Prop :=
  0<curve b ∧ 0<v.rootU ∧ 0≤v.rootL ∧ 0≤v.gauss ∧ b.ku≤v.rootU^2 ∧
  v.rootL^2≤b.kl ∧ 22/7≤2*curve b*v.gauss^2 ∧ maxWeight b v≤9 ∧ AngleOK b ∧ adjoint b v<99/100

def Valid (b : Box) (v : Constants) : Prop :=
  7/2≤b.al ∧ b.al≤b.au ∧ b.au≤6 ∧ 0≤b.kl ∧ 0≤b.jl ∧
  0<v.rho ∧ 0<v.time ∧ b.au≤299*v.rho^2 ∧ 1≤299*b.al*v.time^2 ∧
    (direct b v<998/1000 ∨ AngularOK b v)
instance (b : Box) (v : Constants) : Decidable (Valid b v) := by
  unfold Valid AngularOK AngleOK;infer_instance

def Inside (b : Box) (a k j : ℝ) : Prop :=
  (b.al:ℝ)≤a ∧ a≤b.au ∧ (b.kl:ℝ)≤k ∧ k≤b.ku ∧ (b.jl:ℝ)≤j ∧ j≤b.ju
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

end Borcea.OuterPade
