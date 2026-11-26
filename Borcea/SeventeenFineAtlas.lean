import Borcea.SeventeenFineSigned
import Borcea.SeventeenFiniteClosureProductBounds

namespace Borcea.FiniteExclusions.SharpLog
open BorceaVariance CentroidCover FiniteCells

/-- One closed range of degrees and a shared rational estimate on its logarithm. -/
structure Range where
  first : ℕ
  last : ℕ
  logPower : ℕ
  radius : ℚ
  ordinary : ℚ

def Range.logLower (e : Range) : ℚ :=
  ((e.logPower:ℚ)*(69314718/100000000)+1-(2:ℚ)^e.logPower/(e.first:ℚ)^8)/8

private theorem log_sound (e : Range) (hfirst : 0<e.first) {m : ℕ} (hm : e.first≤m+1) :
    (e.logLower:ℝ)≤Real.log ((m:ℝ)+1) := by
  let x := (e.first:ℝ)^8/(2:ℝ)^e.logPower
  have h0 : 0 < (e.first:ℝ) := by exact_mod_cast hfirst
  have hx : 0<x := by dsimp [x]; positivity
  have h := Real.one_sub_inv_le_log_of_pos hx
  have hid : Real.log x = 8*Real.log (e.first:ℝ)-(e.logPower:ℝ)*Real.log 2 := by
    dsimp [x]
    rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    norm_num
  have hinv : x⁻¹ = (2:ℝ)^e.logPower/(e.first:ℝ)^8 := by simp [x]
  rw [hid,hinv] at h
  have hlog := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) e.logPower)
  apply le_trans _ (Real.log_le_log h0 (show (e.first:ℝ) ≤ (m:ℝ)+1 by exact_mod_cast hm))
  unfold Range.logLower
  push_cast
  linarith

def Range.Good (e : Range) : Prop :=
  3≤e.first ∧ e.last≤350 ∧ 0≤e.ordinary ∧ (e.last:ℚ)^3 ≤ e.ordinary^17

instance (e : Range) : Decidable e.Good := by unfold Range.Good; infer_instance

def Range.Fits (e : Range) (t : Band) (U : ℕ → ℚ) : Prop :=
  2 ≤ t.lo ∧ t.logLower ≤ e.logLower ∧ ∀ i : Fin e.last, e.first ≤ i.val+1 →
    t.lo ≤ i.val ∧ i.val ≤ t.hi ∧ finiteRadius1710 (i.val+1) ≤ e.radius ∧
     (((i.val:ℚ)-1)/(i.val:ℚ))*U i.val ≤ t.variance

instance (e : Range) (t : Band) (U : ℕ→ℚ) : Decidable (e.Fits t U) := by unfold Range.Fits; infer_instance

def dyadicCap (k m : ℕ) : ℚ := 1+(k:ℚ)*(11/8)/((m:ℚ)+1)

def Range.domain (e : Range) : Cell := ⟨⟨0,e.radius⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩

inductive Atlas where
  | low (t : Band) (tree : Tree)
  | split (k : ℕ) (upper : Band) (tree : Tree) (lower : Atlas)

abbrev Checker := ℚ → Band → Tree → Cell → Bool

def Normalized (check : Checker) : Prop := ∀ {P : ℚ} (t : Band) (tree : Tree) (radius : ℚ)
    (verified : check P t tree ⟨⟨0,radius⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩=true)
    {m : ℕ} (hL : 2 ≤ t.lo) (hm : t.lo≤m) (hmH : m≤t.hi)
    (hlog : (t.logLower:ℝ)≤Real.log ((m:ℝ)+1)) (z : Fin (m+1) → ℂ) (i : Fin (m+1))
    (a : ℝ) (ha : 0≤a) (hmax : a≤(radius:ℝ)) (hi : z i=(a:ℂ)) (c : ℂ) (hz : ∑ j,z j=0)
    (cost : ∑ j,dist (z j) c^(17/10:ℝ)<(m+1:ℕ))
    (hf : ∀ w, (rootPoly z).derivative.eval w=0 → 1<dist (z i) w)
    (U : ℝ) (hU : (∑ j,‖z j‖^2)/((m+1:ℕ):ℝ)≤U)
    (hUV : (((m+1:ℕ):ℝ)-2)/(((m+1:ℕ):ℝ)-1)*U ≤ (t.variance:ℝ))
    (hP : ∏ j, ‖z j‖ ≤ (P:ℝ)), False

def Atlas.ValidWith (check : Checker) (e : Range) (P : ℚ) : Atlas → Prop
  | .low t tree => e.Fits t (fun _ => e.ordinary) ∧
    check P t tree e.domain
  | .split k t tree lower => k≤5 ∧ e.Fits t (dyadicCap k) ∧
    check P t tree e.domain ∧ lower.ValidWith check e ((2:ℚ)⁻¹^k)

abbrev Atlas.Valid := Atlas.ValidWith (SignedCover.acceptsWith register)

theorem degreeBound_of_atlasWith (check : Checker) (rule : Normalized check) (e : Range) (aTree : Atlas) (valid : aTree.ValidWith check e 1) (good : e.Good)
    {n : ℕ} (hn : e.first≤n) (hN : n≤e.last) {p : ℝ} (hp : 17/10≤p) : DegreeBound n p := by
  obtain ⟨first,last,Vpos,Vpow⟩ := good
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  intro w i
  apply MarkedBound.mono (p:=17/10) _ (by norm_num) hp
  by_contra hbad
  obtain ⟨z,a,c,ha,hi,hz,cost,hfar⟩ := normalize_strict_counterexample
    (by omega : 2≤m+1) (by norm_num : 0<(17/10:ℝ)) w i hbad
  have h17 : ∑j, ‖z j-c‖^(17/10:ℝ)<(m+1:ℕ) := by simpa only [dist_eq_norm] using cost
  have h33 := trial_cost_mono_unit (by omega : 0<m+1) (by norm_num : (0:ℝ)<33/20)
    (by norm_num : (33/20:ℝ)≤17/10) (fun j => ‖z j-c‖) (fun _ => norm_nonneg _) h17
  have logle := log_sound e (by omega) hn
  have raw : (∑j, ‖z j‖^2)/((m+1:ℕ):ℝ)≤e.ordinary := by
    apply seventeenTenths_ordinary_cap (by omega) z c hz cost.le (by exact_mod_cast Vpos)
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (show ((m+1:ℕ):ℝ)≤e.last by exact_mod_cast hN) 3).trans
      (by exact_mod_cast Vpow)
  have here (P : ℚ) (t : Band) (tree : Tree) (U : ℕ→ℚ) (fit : e.Fits t U)
      (checked : check P t tree e.domain)
      (cap : (∑j, ‖z j‖^2)/((m+1:ℕ):ℝ)≤U m) (prod : ∏j, ‖z j‖≤(P:ℝ)) : False := by
    obtain ⟨two,loglow,rows⟩ := fit
    obtain ⟨lo,hi',rad,ratio⟩ := rows ⟨m,by omega⟩ hn
    have hrad := (seventeenTenths_finite_radius (by omega : 3≤m+1) (by omega) z i a hi c hz cost
      (fun w hw => (hfar w hw).le)).le.trans (Rat.cast_le.mpr rad)
    apply rule t tree e.radius checked two lo hi' ((Rat.cast_le.mpr loglow).trans logle)
      z i a ha hrad hi c hz cost hfar (U m) cap _ prod
    rw [show ((((m+1:ℕ):ℝ)-2)/(((m+1:ℕ):ℝ)-1))=((m:ℝ)-1)/(m:ℝ) by push_cast; ring]
    exact_mod_cast ratio
  have go (T : Atlas) (P : ℚ) (v : T.ValidWith check e P) (hP : ∏j, ‖z j‖≤(P:ℝ)) : False := by
    induction T generalizing P with
    | low t tree => exact here P t tree _ v.1 v.2 raw hP
    | split k t tree lower ih =>
      obtain ⟨hk,fit,check,vl⟩ := v
      by_cases hlow : ∏j, ‖z j‖≤(2:ℝ)⁻¹^k
      · apply ih _ vl
        simpa only [Rat.cast_pow,Rat.cast_inv,Rat.cast_ofNat] using hlow
      · have hs := dyadic_slab1710 (by omega : 0<m+1) z c hz h17.le k hk (le_of_not_ge hlow)
        apply here P t tree (dyadicCap k) fit check _ hP
        simpa only [dyadicCap,Rat.cast_add,Rat.cast_one,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,
          Rat.cast_ofNat,Nat.cast_add,Nat.cast_one] using hs
  apply go aTree 1 valid
  simpa [rootPoly,Polynomial.eval_prod] using (strict_centroid_product_33_20 z c hz h33).le

theorem degreeBound_of_atlas (e : Range) (aTree : Atlas) (valid : aTree.Valid e 1) (good : e.Good)
    {n : ℕ} (hn : e.first≤n) (hN : n≤e.last) {p : ℝ} (hp : 17/10≤p) : DegreeBound n p :=
  degreeBound_of_atlasWith _ @normalized_fine_cover e aTree valid good hn hN hp

end Borcea.FiniteExclusions.SharpLog
