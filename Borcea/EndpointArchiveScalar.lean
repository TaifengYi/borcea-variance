import Borcea.EndpointArchiveSymbolCheck

namespace Borcea.ArchiveSymbol

def Gval {α : Type*} [Field α] (e g : α) := (1+e)/((1-e)*(1-g))

def lowerVal {α : Type*} [Field α] (e g : α) := (1-e)/((1+e)*(1+g))

/-- This expanded form of G''/2 is increasing in both normalized displacements. -/
def curvature {α : Type*} [Field α] (e g U V : α) :=
  2/((1-e)^3*(1-g)*U^2)+2/((1-e)^2*(1-g)^2*U*V)+
    (1+e)/((1-e)*(1-g)^3*V^2)

theorem curvature_eq {e g U V : ℝ} (he : 0≤e) (he1 : e<1) (hg1 : g<1)
    (hu : 0<U) (hv : 0<V) :
    Gval e g*(2/((1-e)^2*(1+e)*U^2) + 2/((1-e^2)*(1-g)*U*V) + 1/((1-g)^2*V^2)) =
    curvature e g U V := by
  have h1 : 0<1-e := by linarith
  have h2 : 0<1-g := by linarith
  have h3 : 0<1+e := by linarith
  rw [show 1-e^2=(1-e)*(1+e) by ring]
  unfold Gval curvature
  field_simp

private theorem monotone_cost {e g E G U V : ℝ} (he : 0≤e) (hg : 0≤g)
    (heE : e≤E) (hgG : g≤G) (he1 : E<1) (hg1 : G<1) (hu : 0<U) (hv : 0<V) :
    Gval e g≤Gval E G ∧ lowerVal E G≤lowerVal e g ∧ curvature e g U V≤curvature E G U V := by
  have e1 : 0<1-e := by linarith
  have g1 : 0<1-g := by linarith
  have E1 : 0<1-E := by linarith
  have G1 : 0<1-G := by linarith
  have eN : 0≤E := he.trans heE
  have gN : 0≤G := hg.trans hgG
  have heD : 1-E≤1-e := by linarith
  have hgD : 1-G≤1-g := by linarith
  constructor
  · unfold Gval
    gcongr
  constructor
  · unfold lowerVal
    gcongr
  · unfold curvature
    gcongr

def costOK (R C η W X δ ε : ℚ) : Bool :=
  let U := 1-W/R
  let V := 1-W/C
  let e := X/U
  let g := X/V
  let base := η/(C+R)
  decide (0<W ∧ 0≤X ∧ X<U ∧ X<V ∧ 0≤δ ∧
    (ε<base*(2-Gval e g) ∨ ε<base*(lowerVal e g-δ*curvature e g U V)))

/-- A rational upper bound for the displacement and collision error turns either
archived lower bound into a strict contradiction to the primitive ceiling. -/
theorem costOK_sound {R C η W X D ε : ℚ} (h : costOK R C η W X D ε=true)
    (hR : 0<(R:ℝ)) (hC : 0<(C:ℝ)) (hη : 0<(η:ℝ)) (hε : 0≤(ε:ℝ))
    {x δ L I : ℝ} (hx : 0≤x) (hxX : x≤X) (hδ : 0≤δ) (hδD : δ≤D)
    (hphys :
      let U : ℝ := 1-(W:ℝ)/R
      let V : ℝ := 1-(W:ℝ)/C
      0<U → U<1 → 0<V → x<U → x<V →
      (η:ℝ)/(C+R)≤L ∧ L*(2-Gval (x/U) (x/V))≤I ∧
        L*(lowerVal (x/U) (x/V)-δ*curvature (x/U) (x/V) U V)≤I) :
    (ε:ℝ)<I := by
  let U : ℝ := 1-(W:ℝ)/R
  let V : ℝ := 1-(W:ℝ)/C
  let e := x/U
  let g := x/V
  let E := (X:ℝ)/U
  let J := (X:ℝ)/V
  let base := (η:ℝ)/((C:ℝ)+R)
  simp only [costOK,decide_eq_true_eq] at h
  have hw : (0:ℝ)<W := by exact_mod_cast h.1
  have hX : (0:ℝ)≤X := by exact_mod_cast h.2.1
  have hU : (X:ℝ)<U := by dsimp [U]; exact_mod_cast h.2.2.1
  have hV : (X:ℝ)<V := by dsimp [V]; exact_mod_cast h.2.2.2.1
  have hU0 := hX.trans_lt hU
  have hV0 := hX.trans_lt hV
  have hU1 : U<1 := by dsimp [U]; linarith only [div_pos hw hR]
  have hE1 : E<1 := (div_lt_one hU0).mpr hU
  have hJ1 : J<1 := (div_lt_one hV0).mpr hV
  have he : 0≤e := div_nonneg hx hU0.le
  have hg : 0≤g := div_nonneg hx hV0.le
  have heE : e≤E := div_le_div_of_nonneg_right hxX hU0.le
  have hgJ : g≤J := div_le_div_of_nonneg_right hxX hV0.le
  obtain ⟨hG,hl,hQ⟩ := monotone_cost he hg heE hgJ hE1 hJ1 hU0 hV0
  obtain ⟨hbase,habs,hcol⟩ := hphys hU0 hU1 hV0 (hxX.trans_lt hU) (hxX.trans_lt hV)
  change base≤L at hbase
  change L*(2-Gval e g)≤I at habs
  change L*(lowerVal e g-δ*curvature e g U V)≤I at hcol
  have hbase0 : 0<base := div_pos hη (add_pos hC hR)
  have htest : (ε:ℝ)<base*(2-Gval E J) ∨
      (ε:ℝ)<base*(lowerVal E J-(D:ℝ)*curvature E J U V) := by
    dsimp [base,E,J,U,V,Gval,lowerVal,curvature]
    exact_mod_cast h.2.2.2.2.2
  rcases htest with ha|hc
  · have hpos : 0<2-Gval E J := pos_of_mul_pos_right (hε.trans_lt ha) hbase0.le
    exact ha.trans_le ((mul_le_mul hbase (by linarith only [hG]) hpos.le (hbase0.le.trans hbase)).trans habs)
  · have heD : 0<1-E := by linarith
    have hgD : 0<1-J := by linarith
    have hEN := he.trans heE
    have hQ0 : 0≤curvature E J U V := by dsimp [curvature]; positivity
    have hcost := mul_le_mul_of_nonneg_left hQ hδ |>.trans (mul_le_mul_of_nonneg_right hδD hQ0)
    have hpos := pos_of_mul_pos_right (hε.trans_lt hc) hbase0.le
    exact hc.trans_le ((mul_le_mul hbase (by linarith only [hl,hcost]) hpos.le (hbase0.le.trans hbase)).trans hcol)

end Borcea.ArchiveSymbol

