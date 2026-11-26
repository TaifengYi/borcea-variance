import Borcea.CentroidPanelFixed

namespace Borcea.FiniteExclusions.Panel.Fixed

open BorceaVariance BorceaVariance.Certificate LowDegreeCover.ProjectedQuadrature
open QuadraticTangZhang

inductive Profile where
  | beta | linear | retainedBeta | retainedLinear
  deriving Inhabited

def pick : ℕ → Profile
  | 0 => .beta | 1 => .linear | 2 => .retainedBeta | _ => .retainedLinear

def Profile.base (f : Profile) (m : ℕ) (H A K ah u t : ℚ) : ℚ :=
  let d := max 0 (1-ah*u)
  match f with
  | .beta => quadraticValue H A t
  | .linear => linearValue K t
  | .retainedBeta => retainedBaseRat m (d^2) (quadraticValue H A t)
  | .retainedLinear => retainedBaseRat m d (linearValue K t)

def Profile.weight (f : Profile) (m : ℕ) (s : ℚ) : ℚ :=
  match f with
  | .beta => cb m s
  | .linear => cl m s
  | _ => s

def Profile.power (f : Profile) (x : ℚ) (e : ℕ) : ℚ :=
  match f with
  | .beta | .retainedBeta => upperHalfPower precision x e
  | _ => upperPower precision x e

def Profile.powerNum (f : Profile) (x : ℚ) (e : ℕ) : ℕ :=
  match f with
  | .beta | .retainedBeta => halfNum precision x e
  | _ => powNum precision (up precision x) e e

theorem Profile.power_le (f : Profile) (x : ℚ) (e : ℕ) :
    f.power x e ≤ val precision (f.powerNum x e) := by
  cases f with
  | beta => exact half_bound (S:=precision) (by decide) x e
  | linear => exact whole_bound (S:=precision) (by decide) x e
  | retainedBeta => exact half_bound (S:=precision) (by decide) x e
  | retainedLinear => exact whole_bound (S:=precision) (by decide) x e

def Profile.weightNum (f : Profile) (m : ℕ) (s : ℚ) : ℕ :=
  let w := match f with
    | .beta => min (upperRoot s) (half precision ((m:ℚ)/(m-1:ℕ)) (m-1)*s)
    | .linear => cl m s
    | _ => s
  up precision (m*w)

theorem Profile.weight_le (f : Profile) (m : ℕ) {s : ℚ} (hs : 0≤s) :
    m*f.weight m s ≤ val precision (f.weightNum m s) := by
  cases f
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)) (le_val_up (by decide) _)
    exact min_le_min le_rfl (mul_le_mul_of_nonneg_right (half_bound (by decide) _ _) hs)
  all_goals exact le_val_up (by decide) _

private theorem weight_nonneg (f : Profile) (m : ℕ) {s : ℚ} (hs : 0≤s) : 0≤m*f.weight m s := by
  apply mul_nonneg (Nat.cast_nonneg m)
  cases f
  · have h : 0≤omissionBound m := by
      exact_mod_cast (omissionConstant_nonneg m 1).trans (omissionBound_sound m)
    exact le_min (upperRoot_spec _).1 (mul_nonneg h hs)
  · unfold Profile.weight cl
    positivity
  all_goals exact hs

theorem selected_segment (f : Profile) (m : ℕ) (s H A K ah l u : ℚ) :
    segment m s H A K ah l u ≤ m*f.weight m s*chordOne l u
      (f.power (f.base m H A K ah u l) (m-1)) (f.power (f.base m H A K ah u u) (m-1)) := by
  cases f
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

def numerator (j w l u : ℕ) : ℕ := w*((3*j+1)*l+(3*j+2)*u)
def denominator (N : ℕ) : ℕ := 6*N^2*precision^2

private theorem chord_bound {N : ℕ} (hN : 0<N) (j w a b : ℕ)
    {c x y : ℚ} (hc : 0≤c) (cw : c≤val precision w)
    (xa : x≤val precision a) (yb : y≤val precision b) :
    c*chordOne (grid N j) (grid N (j+1)) x y ≤ val (denominator N) (numerator j w a b) := by
  have npos : (0:ℚ)<N := by exact_mod_cast hN
  have sp : (0:ℚ)<precision := by decide
  let l := grid N j
  let u := grid N (j+1)
  have hl : 0≤l := by dsimp [l,grid]; positivity
  have len : u-l = 1/(N:ℚ) := by dsimp [u,l,grid]; push_cast; ring
  have du : 0≤u-l := len ▸ by positivity
  have ca : 0≤(u-l)*(l/2+(u-l)/6) := by positivity
  have cb' : 0≤(u-l)*(l/2+(u-l)/3) := by positivity
  change c*chordOne l u x y ≤ _
  calc
    _ ≤ c*chordOne l u (val precision a) (val precision b) := by
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left xa ca)
        (mul_le_mul_of_nonneg_left yb cb')) hc
    _ ≤ val precision w*chordOne l u (val precision a) (val precision b) := by
      apply mul_le_mul_of_nonneg_right cw
      exact add_nonneg (mul_nonneg ca (val_nonneg ..)) (mul_nonneg cb' (val_nonneg ..))
    _ = _ := by
      dsimp [l,u,grid,chordOne,val,denominator,numerator]
      push_cast
      field_simp
      ring

def segmentNum (f : Profile) (m N j : ℕ) (s H A K ah : ℚ) : ℕ :=
  let l := grid N j
  let u := grid N (j+1)
  let z := fun t => f.powerNum (f.base m H A K ah u t) (m-1)
  numerator j (f.weightNum m s) (z l) (z u)

theorem segment_bound (f : Profile) (m N j : ℕ) (hN : 0<N) (s H A K ah : ℚ) (hs : 0≤s) :
    segment m s H A K ah (grid N j) (grid N (j+1)) ≤ val (denominator N) (segmentNum f m N j s H A K ah) :=
  (selected_segment ..).trans (chord_bound hN j _ _ _ (weight_nonneg f m hs) (f.weight_le m hs)
    (f.power_le ..) (f.power_le ..))

def sumNum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumNum f n + f n

theorem sumNum_eq (f : ℕ → ℕ) (n : ℕ) : sumNum f n = ∑j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp [sumNum]
  | succ n ih => simp [sumNum,ih,Finset.sum_range_succ]

def score (m N bits : ℕ) (b : Box) (M H K : ℚ) : ℚ :=
  let f := fun j => pick ((bits >>> (2*j))%4)
  let total := sumNum (fun j => segmentNum (f j) m N j b.sh H b.betaAA K b.ah) N
  K^m + ((m:ℚ)/(m+1))*M*b.rh*(upperRoot b.sh)^m + b.ah^2*val (denominator N) total

theorem score_bound (m N bits : ℕ) (hN : 0<N) (b : Box) (M H K : ℚ) (hs : 0≤b.sh) :
    Source14.value m N b M H K ≤ score m N bits b M H K := by
  unfold Source14.value score
  dsimp only
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [sumNum_eq]
  simp only [val,Nat.cast_sum,Finset.sum_div]
  apply Finset.sum_le_sum
  intro j _
  exact segment_bound _ m N j hN _ _ _ _ _ hs

end Borcea.FiniteExclusions.Panel.Fixed
