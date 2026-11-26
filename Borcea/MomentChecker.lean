import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Borcea.MomentWitnesses

/-! Exact interval verification for the two-point centered moment certificates. -/
namespace Borcea.MomentCertificate

structure PowerFraction where
  num : ℕ
  den : ℕ
  den_pos : 0 < den

noncomputable def PowerFraction.val (e : PowerFraction) : ℝ := (e.num:ℝ)/e.den
private theorem val_nonneg (e : PowerFraction) : 0 ≤ e.val := by unfold PowerFraction.val; positivity

structure MomentTest where
  outerProduct : PowerFraction
  middle : PowerFraction
  inner : PowerFraction
  outer : PowerFraction
  limit : PowerFraction

private abbrev D : ℕ := 32768
private abbrev G : ℕ := 68719476736

private def powerTest (u d h k w : ℕ) : Bool :=
  decide (u^h * G^k ≤ w^k * d^h)

private def cellTest (s : MomentTest) (a : ℕ) (c : Cell) : Bool :=
  decide (a ≤ c.right ∧ c.right ≤ 16384) &&
  powerTest (c.right*(D-c.right)) (D^2) s.outerProduct.num s.outerProduct.den c.productPower &&
  powerTest c.right D s.middle.num s.middle.den c.middleLeft &&
  powerTest (D-a) D s.middle.num s.middle.den c.middleRight &&
  powerTest c.right D s.inner.num s.inner.den c.innerLeft &&
  powerTest (D-a) D s.inner.num s.inner.den c.innerRight &&
  powerTest (c.innerLeft+c.innerRight) G s.outer.num s.outer.den c.outerPower &&
  decide (s.limit.den*c.productPower*(c.middleLeft+c.middleRight)*c.outerPower < s.limit.num*G^3)

def MomentTest.cover (s : MomentTest) (a : ℕ) : List Cell → Bool
  | [] => decide (a = 16384)
  | c :: cs => cellTest s a c && s.cover c.right cs

private noncomputable abbrev scaled (w : ℕ) : ℝ := (w : ℝ) / G
private noncomputable abbrev endpoint (a : ℕ) : ℝ := (a : ℝ) / D

private theorem powerTest_sound {u d h k w : ℕ} (hd : 0 < d) (hk : 0 < k)
    (ht : powerTest u d h k w = true) :
    ((u : ℝ) / d) ^ ((h : ℝ) / k) ≤ scaled w := by
  have ht' : u ^ h * G ^ k ≤ w ^ k * d ^ h := of_decide_eq_true ht
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [div_eq_mul_inv (h : ℝ), Real.rpow_natCast_mul (by positivity)]
  apply (Real.rpow_inv_le_iff_of_pos (by positivity) (by unfold scaled; positivity) hk').2
  rw [Real.rpow_natCast, div_pow, scaled, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast ht'

noncomputable def MomentTest.ratio (s : MomentTest) (x : ℝ) : ℝ :=
  (x*(1-x))^s.outerProduct.val * (x^s.middle.val+(1-x)^s.middle.val) *
    (x^s.inner.val+(1-x)^s.inner.val)^s.outer.val

private theorem complement (a : ℕ) (ha : a ≤ D) :
    1 - endpoint a = endpoint (D - a) := by
  unfold endpoint
  rw [Nat.cast_sub ha]
  norm_num
  ring

private theorem cellTest_sound {s : MomentTest} {a : ℕ} {c : Cell} (ht : cellTest s a c = true)
    {x : ℝ} (ha : endpoint a ≤ x) (hb : x ≤ endpoint c.right) :
    s.ratio x < s.limit.val := by
  simp only [cellTest, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hab, hmax⟩, hp⟩, hml⟩, hmr⟩, hil⟩, hir⟩, ho⟩, hcost⟩ := ht
  have had : a ≤ D := by unfold D; omega
  have hbd : c.right ≤ D := by unfold D; omega
  have hhalf : endpoint c.right ≤ 1 / 2 := by
    unfold endpoint
    exact (div_le_div_iff₀ (by norm_num) (by norm_num)).2 (by exact_mod_cast (by unfold D; omega : c.right * 2 ≤ 1 * D))
  have hx : 0 ≤ x := le_trans (by unfold endpoint; positivity) ha
  have hx' : 0 ≤ 1 - x := by linarith
  have hcx : 1 - x ≤ endpoint (D - a) := by rw [← complement _ had]; linarith
  have hprod : x * (1 - x) ≤
      ((c.right * (D - c.right) : ℕ) : ℝ) / (D ^ 2 : ℕ) := by
    have hm : x * (1 - x) ≤ endpoint c.right * (1 - endpoint c.right) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 1 - endpoint c.right - x by linarith)]
    rw [complement _ hbd] at hm
    convert hm using 1
    unfold endpoint
    push_cast
    ring
  have get {u d w : ℕ} (e : PowerFraction) (hd : 0 < d) (ht : powerTest u d e.num e.den w = true)
      {v : ℝ} (hv : 0 ≤ v) (hu : v ≤ (u:ℝ)/d) : v^e.val ≤ scaled w :=
    (Real.rpow_le_rpow hv hu (val_nonneg e)).trans (powerTest_sound hd e.den_pos ht)
  have h₁ := get s.outerProduct (by decide) hp (mul_nonneg hx hx') hprod
  have h₂ := get s.middle (by decide) hml hx hb
  have h₃ := get s.middle (by decide) hmr hx' hcx
  have h₄ := get s.inner (by decide) hil hx hb
  have h₅ := get s.inner (by decide) hir hx' hcx
  have hsum : x^s.inner.val+(1-x)^s.inner.val ≤ scaled (c.innerLeft+c.innerRight) := by
    simpa only [scaled,Nat.cast_add,add_div] using add_le_add h₄ h₅
  have h₆ := get s.outer (by decide) ho (by positivity) hsum
  have hc : (s.limit.den:ℝ)*c.productPower*(c.middleLeft+c.middleRight:ℝ)*c.outerPower <
      s.limit.num*(G:ℝ)^3 := by exact_mod_cast hcost
  unfold MomentTest.ratio
  apply lt_of_le_of_lt (mul_le_mul (mul_le_mul h₁ (add_le_add h₂ h₃) (by positivity)
      (by unfold scaled; positivity)) h₆ (by positivity) (by unfold scaled; positivity))
  unfold scaled PowerFraction.val
  apply (lt_div_iff₀ (by exact_mod_cast s.limit.den_pos)).2
  norm_num [G] at hc ⊢
  nlinarith only [hc]

private theorem cover_sound {s : MomentTest} {cs : List Cell} {a : ℕ} (hc : s.cover a cs = true)
    {x : ℝ} (hl : endpoint a ≤ x) (hr : x ≤ 1/2) (hn : x < 1/2 ∨ cs ≠ []) :
    s.ratio x < s.limit.val := by
  induction cs generalizing a with
  | nil =>
    simp [MomentTest.cover] at hc
    subst a
    norm_num [endpoint] at hl
    simp_all
    linarith
  | cons c cs ih =>
    simp only [MomentTest.cover, Bool.and_eq_true] at hc
    obtain ⟨hv, htail⟩ := hc
    by_cases h : x ≤ endpoint c.right
    · exact cellTest_sound hv hl h
    · apply ih htail (le_of_not_ge h) (by
        rcases lt_or_eq_of_le hr with ht | he
        · exact Or.inl ht
        · right
          intro hnil
          subst cs
          have hlast : c.right = 16384 := of_decide_eq_true htail
          norm_num [endpoint, hlast, he] at h)

theorem MomentTest.ratio_lt (s : MomentTest) {cs : List Cell} (hc : s.cover 0 cs = true)
    (hne : cs ≠ []) {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1) : s.ratio x < s.limit.val := by
  have half {v : ℝ} (hv : 0 ≤ v) (hhalf : v ≤ 1/2) : s.ratio v < s.limit.val :=
    cover_sound hc (by simpa [endpoint] using hv) hhalf (Or.inr hne)
  by_cases h : x ≤ 1/2
  · exact half hx h
  · have hs := half (v := 1-x) (by linarith) (by linarith)
    simpa only [MomentTest.ratio, sub_sub_cancel, mul_comm (1-x) x,
      add_comm ((1-x)^(_ : ℝ)) (x^(_ : ℝ))] using hs

end Borcea.MomentCertificate
