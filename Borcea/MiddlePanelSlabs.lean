import Borcea.MiddlePanelChecker
import Borcea.LowDegreeNormalization
import Borcea.FastCover

namespace Borcea.LowDegreeCover.MiddlePanels
open BorceaVariance FiniteExclusions FiniteCells UniformBoxes FastCover

def SlabExcludes (m : ℕ) (U₀ lo hi : ℚ) : Prop :=
  ∀ w : Configuration m, (∑ j,w.z j)=0 →
    1≤(∑j,‖w.z j‖^2)/((m:ℝ)+1) → (∑j,‖w.z j‖^2)/((m:ℝ)+1)≤(U₀:ℝ) →
    ∀ c : ℂ, ∑j,‖w.z j-c‖^(17/10:ℝ)≤(m+1:ℕ) → w.inCell inner →
    (lo:ℝ)≤∏j,‖w.z j‖ → (∏j,‖w.z j‖)≤(hi:ℝ) → False

def leaf (m : ℕ) (U V logN : ℚ) (rows : RowBank) (logs : ℕ→LogRow) (data : ℕ→Row)
    (hint : Hint) (c : Cell) : Bool := accepts m c U V logN rows logs (data hint.code)

theorem of_bank (m : ℕ) (hm : 6≤m) (hM : m≤39) (U₀ lo hi U V logN : ℚ)
    (rows : RowBank) (logs : ℕ→LogRow) (data : ℕ→Row) (boxes : Bank) (tree : Tree) (root : Region)
    (cap : VarianceScan.slabCap (m+1) lo U₀≤U) (crit : ((m:ℚ)-1)/m*U≤V)
    (logOK : Support.logUpperOK (1/((m:ℚ)+1)) (-logN)=true)
    (domain : root.val=⟨⟨0,8⟩,⟨0,1⟩,⟨0,1⟩,⟨0,hi⟩⟩)
    (geometry : FastCover.check (fun j=>(boxes.get j).region) tree root=true)
    (valid : boxes.test (leaf m U V logN rows logs data)=true) :
    SlabExcludes m U₀ lo hi := by
  intro w hz floorU hU₀ c hc innerMem loM hiM
  have hm0 : 0<m := by omega
  have moment := MomentCertificate.seventeenTenths_sharpBudget w.z c hz hc
  have capR := VarianceScan.slabCap_sound (by omega : 0<m+1) w.z loM moment
    (by simpa using hU₀ : (∑j,‖w.z j‖^2)/((m+1:ℕ):ℝ)≤(U₀:ℝ))
  have hu : (∑j,‖w.z j‖^2)/((m:ℝ)+1)≤(U:ℝ) := by simpa using capR.trans (Rat.cast_le.mpr cap)
  have hv := w.varianceBound_sound hm0 hz inner innerMem (by decide) hu
  have vcap : varianceBound m inner.box U ≤ ((m:ℚ)-1)/m*U := by
    unfold varianceBound
    split_ifs <;> first | exact min_le_left _ _ | rfl
  have critV : secondMoment w.critical≤(V:ℝ) := hv.trans (Rat.cast_le.mpr (vcap.trans crit))
  have p : 0<(m:ℝ)+1 := by positivity
  have l := Support.logUpper_sound logOK (x:=1/((m:ℝ)+1)) (by positivity) (by push_cast; rfl)
  rw [Real.log_div one_ne_zero p.ne',Real.log_one,zero_sub] at l
  push_cast at l
  have ll : (logN:ℝ)≤Real.log ((m:ℝ)+1) := by linarith
  have inside : w.inCell root.val := by
    rw [domain]
    obtain ⟨⟨a0,a5⟩,rr,ss,prod,_⟩ := innerMem
    change w.a≤(5:ℝ) at a5
    exact ⟨⟨a0,a5.trans (by norm_num)⟩,rr,ss,prod,hiM⟩
  obtain ⟨j,hit⟩ := FastCover.covered _ tree geometry inside
  exact excludes hm hM w _ hit hz c hc floorU hu critV ll rows logs _ (boxes.valid valid j)

theorem degreeBound_of_slabs (m : ℕ) (hm : 6≤m) (hM : m≤39) (U₀ : ℚ)
    (cap : ∀ z : Fin (m+1)→ℂ, (∑j,z j)=0 → variance (17/10) z<1 →
      (∑j,‖z j‖^2)/((m:ℝ)+1)≤(U₀:ℝ))
    (s₀ : SlabExcludes m U₀ 0 (1/32))
    (s₁ : SlabExcludes m U₀ (1/2) 1)
    (s₂ : SlabExcludes m U₀ (1/4) (1/2))
    (s₃ : SlabExcludes m U₀ (1/8) (1/4))
    (s₄ : SlabExcludes m U₀ (1/16) (1/8))
    (s₅ : SlabExcludes m U₀ (1/32) (1/16))
    {p : ℝ} (hp : 17/10≤p) : DegreeBound (m+1) p := by
  apply degreeBound_of_inner_energy (by omega) (by omega) _ hp
  intro w hz hv umin cost here
  obtain ⟨c,hc⟩ := cost
  have hu := cap w.z hz hv
  let M := ∏j,‖w.z j‖
  have nonneg : 0≤M := by dsimp [M]; positivity
  by_cases h₂ : (1/2:ℝ)≤M
  · apply s₁ w hz umin hu c hc here
    · simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using h₂
    · simpa only [Rat.cast_one] using w.product_le
  by_cases h₄ : (1/4:ℝ)≤M
  · apply s₂ w hz umin hu c hc here <;> push_cast <;> linarith
  by_cases h₈ : (1/8:ℝ)≤M
  · apply s₃ w hz umin hu c hc here <;> push_cast <;> linarith
  by_cases h₁₆ : (1/16:ℝ)≤M
  · apply s₄ w hz umin hu c hc here <;> push_cast <;> linarith
  by_cases h₃₂ : (1/32:ℝ)≤M
  · apply s₅ w hz umin hu c hc here <;> push_cast <;> linarith
  apply s₀ w hz umin hu c hc here <;> push_cast <;> linarith

end Borcea.LowDegreeCover.MiddlePanels
