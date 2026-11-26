import Borcea.SmallFiniteChecks
import Borcea.CentroidPanelFixedScore

namespace Borcea.LowDegreeCover.SmallFixed

open BorceaVariance FiniteCells FiniteExclusions Panel.Fixed ProjectedQuadrature

/-- Upper bound for the integral in the low-degree rule 14. The two bits at
    position `j` select a single one of the four proven panel majorants. -/
def integral (m N bits : ℕ) (b : Cell) (H K : ℚ) : ℚ :=
  val (denominator N) (sumNum (fun j => segmentNum (pick ((bits >>> (2*j))%4))
    m N j b.box.sh H b.box.betaAA K b.box.ah) N)

/-- Proposal for the two-bit profile choices. Soundness of the checker
    applies to every mask independently of this search. -/
def bestBits (m N : ℕ) (b : Cell) (H K : ℚ) : ℕ := Id.run do
  let mut bits := 0
  for j in [0:N] do
    let score := fun k => segmentNum (pick k) m N j b.box.sh H b.box.betaAA K b.box.ah
    let best := ([1,2,3] : List ℕ).foldl (fun i k => if score k < score i then k else i) 0
    bits := bits + (best <<< (2*j))
  return bits

theorem remainder_le (m N bits : ℕ) (hN : 0<N) (b : Cell) (hs : 0≤b.box.sh) (H K : ℚ) :
    smallRemainder m N b.box H K ≤ integral m N bits b H K := by
  unfold smallRemainder integral
  rw [sumNum_eq]
  simp only [val,Nat.cast_sum,Finset.sum_div]
  apply Finset.sum_le_sum
  intro j _
  exact segment_bound _ m N j hN _ _ _ _ _ hs

def regular (m : ℕ) (b : Cell) (K : ℚ) : ℚ :=
  K^m+((m:ℚ)/(m+1))*(b.m.hi*b.box.rh*(upperRoot b.box.sh)^m)

def check (m N bits : ℕ) (b : Cell) (H K E : ℚ) : Bool :=
  decide (0<N ∧ 0≤b.box.al ∧ 0≤b.box.sl ∧ 0≤b.box.sh ∧
    min (regular m b K) E + b.box.ah^2*integral m N bits b H K < 1)

/-- Reuse the rational checker when the variance, curvature and cap have
    already been evaluated as literal rationals. -/
theorem sound {m N bits : ℕ} {b : Cell} {V H f E K : ℚ}
    (hK : smallFactor m b.box V H f = K) (ok : check m N bits b H K E = true) :
    smallQuadrature m N b V H f E = true := by
  obtain ⟨hN,ha,hl,hh,bound⟩ := of_decide_eq_true ok
  unfold smallQuadrature
  dsimp only
  rw [hK]
  apply decide_eq_true
  refine ⟨hN,ha,hl,?_⟩
  exact lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (remainder_le m N bits hN b hh H K) (sq_nonneg _))) bound

/-- The endpoint check also accepts independently rounded lower curvature and
    upper factor cap. Neither proposed constant has to equal an exact trace
    expression. -/
theorem excludes {m N bits : ℕ} (hm : 7≤m+1) (hn : m+1≤23) (w : Configuration m)
    (hz : ∑j,w.z j=0) (center : ℂ)
    (hc : ∑j,‖w.z j-center‖^(17/10:ℝ)≤(m+1:ℕ)) (b : Cell) (hw : w.inCell b)
    {H K E : ℚ} (hH : (H:ℝ)≤2*w.a*(mean w.q).re-w.a^2*secondMoment w.q)
    (hK : factorMean w.q w.a 1≤(K:ℝ))
    (hE : EndpointTerms.derivativeEnd m b≤E)
    (ok : check m N bits b H K E=true) : False := by
  obtain ⟨hN,al,sl,sh,hit⟩ := of_decide_eq_true ok
  let I := integral m N bits b H K
  have hI := (smallRemainder_sound (by omega : 3≤m) hN w b hw al sl hH hK).trans
    (Rat.cast_le.mpr (remainder_le m N bits hN b sh H K))
  have reg := ProjectedQuadrature.necessary (by omega) w b hw hK hI
  have endpoint := EndpointTerms.derivativeEnd_necessary hm hn w b hw hz center hc hI
  have reg' : (1:ℚ)≤regular m b K+b.box.ah^2*I := by
    apply (Rat.cast_le (K:=ℝ)).mp
    simpa only [Rat.cast_one,regular,I,Nat.cast_add,Nat.cast_one] using reg
  have end' : (1:ℚ)≤E+b.box.ah^2*I := by
    apply (Rat.cast_le (K:=ℝ)).mp
    push_cast
    exact endpoint.trans (add_le_add (Rat.cast_le.mpr hE) le_rfl)
  change min _ _+_*I<1 at hit
  rw [min_def] at hit
  split at hit
  · exact hit.not_ge reg'
  · exact hit.not_ge end'

end Borcea.LowDegreeCover.SmallFixed
