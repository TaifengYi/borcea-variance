import Borcea.CriticalRayUniformHigh
import Borcea.CriticalRayUniformHighCoeffs
import Borcea.CriticalRayPureMoment

namespace Borcea.FiniteExclusions.CriticalRayCertificate.UniformHigh
open BorceaVariance

private def proofs : Array {w : Witness // w.valid=true} := #[
  ⟨row512, valid512⟩,
  ⟨row513, valid513⟩,
  ⟨row514, valid514⟩,
  ⟨row515, valid515⟩,
  ⟨row516, valid516⟩,
  ⟨row517, valid517⟩,
  ⟨row518, valid518⟩,
  ⟨row519, valid519⟩,
  ⟨row520, valid520⟩,
  ⟨row521, valid521⟩,
  ⟨row522, valid522⟩,
  ⟨row523, valid523⟩,
  ⟨row524, valid524⟩,
  ⟨row525, valid525⟩,
  ⟨row526, valid526⟩,
  ⟨row527, valid527⟩,
  ⟨row528, valid528⟩,
  ⟨row529, valid529⟩,
  ⟨row530, valid530⟩,
  ⟨row531, valid531⟩,
  ⟨row532, valid532⟩,
  ⟨row533, valid533⟩,
  ⟨row534, valid534⟩,
  ⟨row535, valid535⟩,
  ⟨row536, valid536⟩,
  ⟨row537, valid537⟩,
  ⟨row538, valid538⟩,
  ⟨row539, valid539⟩,
  ⟨row540, valid540⟩,
  ⟨row541, valid541⟩,
  ⟨row542, valid542⟩,
  ⟨row543, valid543⟩,
  ⟨row544, valid544⟩,
  ⟨row545, valid545⟩,
  ⟨row546, valid546⟩,
  ⟨row547, valid547⟩,
  ⟨row548, valid548⟩,
  ⟨row549, valid549⟩,
  ⟨row550, valid550⟩,
  ⟨row551, valid551⟩,
  ⟨row552, valid552⟩,
  ⟨row553, valid553⟩,
  ⟨row554, valid554⟩,
  ⟨row555, valid555⟩,
  ⟨row556, valid556⟩,
  ⟨row557, valid557⟩,
  ⟨row558, valid558⟩,
  ⟨row559, valid559⟩,
  ⟨row560, valid560⟩,
  ⟨row561, valid561⟩,
  ⟨row562, valid562⟩,
  ⟨row563, valid563⟩,
  ⟨row564, valid564⟩,
  ⟨row565, valid565⟩,
  ⟨row566, valid566⟩,
  ⟨row567, valid567⟩,
  ⟨row568, valid568⟩,
  ⟨row569, valid569⟩,
  ⟨row570, valid570⟩,
  ⟨row571, valid571⟩,
  ⟨row572, valid572⟩,
  ⟨row573, valid573⟩,
  ⟨row574, valid574⟩,
  ⟨row575, valid575⟩]

private def proofAt (j : Fin 32) (side : Fin 2) : {w : Witness // w.valid=true} :=
  proofs[2*j.val+side.val]'(by
    have hs : proofs.size=64 := by decide +kernel
    omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem exact_coeff : ∀ j side, (proofAt j side).val.row=coeff j side := by decide +kernel

theorem physical_floor1710_of_budget {m : ℕ} (hm : 0<m) (hM : m≤299)
    (a : ℝ) (ha : 0≤a) (ha₄ : a≤4) (z : Fin (m+1) → ℂ) (c : ℂ)
    (hz : ∑ j,z j=0) (hcost : ∑ j,‖z j-c‖^(17/10:ℝ) ≤ (m+1:ℕ))
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hfar : ∀ j,1≤‖(a:ℂ)-ζ j‖) (j : Fin 32) (side : Fin 2)
    (haA : (32+(j.val:ℝ))/16≤a) (haB : a≤(33+(j.val:ℝ))/16)
    {T : ℝ} (hT : criticalBudget1710 true m ((∑ k,‖z k‖^2)/((m:ℝ)+1)) ≤ T) :
    let p := coeff j side
    (p.C:ℝ)+p.c₁*a+p.c₂*secondMoment (reciprocalFamily a ζ)-p.L*T ≤
      (mean (reciprocalFamily a ζ)).re := by
  let p := coeff j side
  let w := (proofAt j side).val
  have hw : w.valid=true := (proofAt j side).property
  have he : w.row=p := exact_coeff j side
  have ht : (exponent w.row:ℝ)=criticalExponent1710 true := by rw [he]; norm_num [p,coeff,exponent,criticalExponent1710]
  have hA : (w.row.A:ℝ)≤a := by rw [he]; simpa [p,coeff] using haA
  have hB : a≤(w.row.B:ℝ) := by rw [he]; simpa [p,coeff] using haB
  have hh : w.row.h=0 := by rw [he]; rfl
  have h := w.secondary_floor_of_budget hw hm hM ht hh a ha ha₄ z c hz hcost ζ hζ hfar hA hB hT
  rw [he] at h
  exact h

theorem physical_floor1710 {m : ℕ} (hm : 0<m) (hM : m≤299)
    (a : ℝ) (ha : 0≤a) (ha₄ : a≤4) (z : Fin (m+1) → ℂ) (c : ℂ)
    (hz : ∑ j,z j=0) (hcost : ∑ j,‖z j-c‖^(17/10:ℝ) ≤ (m+1:ℕ))
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hfar : ∀ j,1≤‖(a:ℂ)-ζ j‖) (j : Fin 32) (side : Fin 2)
    (haA : (32+(j.val:ℝ))/16≤a) (haB : a≤(33+(j.val:ℝ))/16) :
    let p := coeff j side
    (p.C:ℝ)+p.c₁*a+p.c₂*secondMoment (reciprocalFamily a ζ)-p.L*(101/100) ≤
      (mean (reciprocalFamily a ζ)).re := by
  apply physical_floor1710_of_budget hm hM a ha ha₄ z c hz hcost ζ hζ hfar j side haA haB
  dsimp only [criticalBudget1710,ite_true]
  apply sub_le_self
  positivity

end Borcea.FiniteExclusions.CriticalRayCertificate.UniformHigh
