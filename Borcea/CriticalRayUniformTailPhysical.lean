import Borcea.CriticalRayUniformTail
import Borcea.CriticalRayUniformTailCoeffs
import Borcea.CriticalRayPureMoment

namespace Borcea.FiniteExclusions.CriticalRayCertificate.UniformTail
open BorceaVariance

private def proofs : Array {w : Witness // w.valid=true} := #[
  ⟨row384, valid384⟩,
  ⟨row385, valid385⟩,
  ⟨row386, valid386⟩,
  ⟨row387, valid387⟩,
  ⟨row388, valid388⟩,
  ⟨row389, valid389⟩,
  ⟨row390, valid390⟩,
  ⟨row391, valid391⟩,
  ⟨row392, valid392⟩,
  ⟨row393, valid393⟩,
  ⟨row394, valid394⟩,
  ⟨row395, valid395⟩,
  ⟨row396, valid396⟩,
  ⟨row397, valid397⟩,
  ⟨row398, valid398⟩,
  ⟨row399, valid399⟩,
  ⟨row400, valid400⟩,
  ⟨row401, valid401⟩,
  ⟨row402, valid402⟩,
  ⟨row403, valid403⟩,
  ⟨row404, valid404⟩,
  ⟨row405, valid405⟩,
  ⟨row406, valid406⟩,
  ⟨row407, valid407⟩,
  ⟨row408, valid408⟩,
  ⟨row409, valid409⟩,
  ⟨row410, valid410⟩,
  ⟨row411, valid411⟩,
  ⟨row412, valid412⟩,
  ⟨row413, valid413⟩,
  ⟨row414, valid414⟩,
  ⟨row415, valid415⟩,
  ⟨row416, valid416⟩,
  ⟨row417, valid417⟩,
  ⟨row418, valid418⟩,
  ⟨row419, valid419⟩,
  ⟨row420, valid420⟩,
  ⟨row421, valid421⟩,
  ⟨row422, valid422⟩,
  ⟨row423, valid423⟩,
  ⟨row424, valid424⟩,
  ⟨row425, valid425⟩,
  ⟨row426, valid426⟩,
  ⟨row427, valid427⟩,
  ⟨row428, valid428⟩,
  ⟨row429, valid429⟩,
  ⟨row430, valid430⟩,
  ⟨row431, valid431⟩,
  ⟨row432, valid432⟩,
  ⟨row433, valid433⟩,
  ⟨row434, valid434⟩,
  ⟨row435, valid435⟩,
  ⟨row436, valid436⟩,
  ⟨row437, valid437⟩,
  ⟨row438, valid438⟩,
  ⟨row439, valid439⟩,
  ⟨row440, valid440⟩,
  ⟨row441, valid441⟩,
  ⟨row442, valid442⟩,
  ⟨row443, valid443⟩,
  ⟨row444, valid444⟩,
  ⟨row445, valid445⟩,
  ⟨row446, valid446⟩,
  ⟨row447, valid447⟩,
  ⟨row448, valid448⟩,
  ⟨row449, valid449⟩,
  ⟨row450, valid450⟩,
  ⟨row451, valid451⟩,
  ⟨row452, valid452⟩,
  ⟨row453, valid453⟩,
  ⟨row454, valid454⟩,
  ⟨row455, valid455⟩,
  ⟨row456, valid456⟩,
  ⟨row457, valid457⟩,
  ⟨row458, valid458⟩,
  ⟨row459, valid459⟩,
  ⟨row460, valid460⟩,
  ⟨row461, valid461⟩,
  ⟨row462, valid462⟩,
  ⟨row463, valid463⟩,
  ⟨row464, valid464⟩,
  ⟨row465, valid465⟩,
  ⟨row466, valid466⟩,
  ⟨row467, valid467⟩,
  ⟨row468, valid468⟩,
  ⟨row469, valid469⟩,
  ⟨row470, valid470⟩,
  ⟨row471, valid471⟩,
  ⟨row472, valid472⟩,
  ⟨row473, valid473⟩,
  ⟨row474, valid474⟩,
  ⟨row475, valid475⟩,
  ⟨row476, valid476⟩,
  ⟨row477, valid477⟩,
  ⟨row478, valid478⟩,
  ⟨row479, valid479⟩,
  ⟨row480, valid480⟩,
  ⟨row481, valid481⟩,
  ⟨row482, valid482⟩,
  ⟨row483, valid483⟩,
  ⟨row484, valid484⟩,
  ⟨row485, valid485⟩,
  ⟨row486, valid486⟩,
  ⟨row487, valid487⟩,
  ⟨row488, valid488⟩,
  ⟨row489, valid489⟩,
  ⟨row490, valid490⟩,
  ⟨row491, valid491⟩,
  ⟨row492, valid492⟩,
  ⟨row493, valid493⟩,
  ⟨row494, valid494⟩,
  ⟨row495, valid495⟩,
  ⟨row496, valid496⟩,
  ⟨row497, valid497⟩,
  ⟨row498, valid498⟩,
  ⟨row499, valid499⟩,
  ⟨row500, valid500⟩,
  ⟨row501, valid501⟩,
  ⟨row502, valid502⟩,
  ⟨row503, valid503⟩,
  ⟨row504, valid504⟩,
  ⟨row505, valid505⟩,
  ⟨row506, valid506⟩,
  ⟨row507, valid507⟩,
  ⟨row508, valid508⟩,
  ⟨row509, valid509⟩,
  ⟨row510, valid510⟩,
  ⟨row511, valid511⟩]

private def proofAt (j : Fin 64) (side : Fin 2) : {w : Witness // w.valid=true} :=
  proofs[2*j.val+side.val]'(by
    have hs : proofs.size=128 := by decide +kernel
    omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem exact_coeff : ∀ j side, (proofAt j side).val.row=coeff j side := by decide +kernel

theorem physical_floor1710_of_budget {m : ℕ} (hm : 0<m) (hM : m≤299)
    (a : ℝ) (ha : 0≤a) (ha₄ : a≤4) (z : Fin (m+1) → ℂ) (c : ℂ)
    (hz : ∑ j,z j=0) (hcost : ∑ j,‖z j-c‖^(17/10:ℝ) ≤ (m+1:ℕ))
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hfar : ∀ j,1≤‖(a:ℂ)-ζ j‖) (j : Fin 64) (side : Fin 2)
    (haA : (192+(j.val:ℝ))/128≤a) (haB : a≤(193+(j.val:ℝ))/128)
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
    (hfar : ∀ j,1≤‖(a:ℂ)-ζ j‖) (j : Fin 64) (side : Fin 2)
    (haA : (192+(j.val:ℝ))/128≤a) (haB : a≤(193+(j.val:ℝ))/128) :
    let p := coeff j side
    (p.C:ℝ)+p.c₁*a+p.c₂*secondMoment (reciprocalFamily a ζ)-p.L*(101/100) ≤
      (mean (reciprocalFamily a ζ)).re := by
  apply physical_floor1710_of_budget hm hM a ha ha₄ z c hz hcost ζ hζ hfar j side haA haB
  dsimp only [criticalBudget1710,ite_true]
  apply sub_le_self
  positivity

end Borcea.FiniteExclusions.CriticalRayCertificate.UniformTail
