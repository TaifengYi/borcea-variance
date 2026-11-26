import Borcea.SmallSupportStage
import Borcea.SmallFiniteGridCheck

namespace Borcea.LowDegreeCover.Staged

open BorceaVariance FiniteCells FiniteExclusions

/-- Dyadic witnesses bound the variance, curvature, factor mean and derivative
endpoint independently of the selected quadrature profiles. -/
structure Panel where
  hint : Hint
  variance : ℚ
  curvature : ℚ
  cap : ℚ
  endpoint : ℚ
  panels : ℕ
  profiles : ℕ

def dyadic (u : ℕ) : ℚ := (u:ℚ)/2^40

def unpack (code : ℕ) : Panel :=
  let word := fun (j : ℕ) => (code >>> (144+64*j)) % 2^64
  let h := word 1
  ⟨⟨code % 2^144⟩, dyadic (word 0),
    if h%2=0 then dyadic (h/2) else -dyadic (h/2+1),
    dyadic (word 2), dyadic (word 3), (code >>> 400)%512, code >>> 409⟩

def proposalFactor {m : ℕ} (tbl : SmallTables (m+1)) (h : Hint) : ℚ :=
  tbl.factors ((h.code/4398046511104/4398046511104)%4096)

def decodeSigned (i : ℕ) : ℤ :=
  if i%2=0 then .ofNat (i/2) else .negSucc (i/2)

def gridCoefficients (payload : ℕ) : SmallGrid.Coefficients :=
  let word := fun (j : ℕ) => (payload >>> (64*j)) % 2^64
  ⟨decodeSigned (word 0),decodeSigned (word 1),decodeSigned (word 2),
    word 3,word 4,word 5,word 6⟩

def mask (v : Panel) : ℕ := v.profiles % (1 <<< (2*v.panels))

def profilesOK (m : ℕ) (v : Panel) (b : Cell) : Bool :=
  let extra := v.profiles >>> (2*v.panels)
  if extra=0 then SmallFixed.check m v.panels (mask v) b v.curvature v.cap v.endpoint
  else SmallGrid.check (gridCoefficients (extra-1)) m v.panels (mask v) b v.curvature v.cap v.endpoint

theorem profiles_sound {m : ℕ} (hm : 2≤m) {v : Panel} {b : Cell} (ok : profilesOK m v b=true) :
    SmallFixed.check m v.panels (mask v) b v.curvature v.cap v.endpoint=true := by
  dsimp only [profilesOK] at ok
  split at ok
  · exact ok
  · exact SmallGrid.sound hm ok

def panelParameters {m : ℕ} (tbl : SmallTables (m+1)) (v : Panel) (b : Cell) : Bool :=
  decide (0≤b.box.al ∧ 0≤b.box.sl ∧
    smallFactor m b.box v.variance v.curvature (proposalFactor tbl v.hint) ≤ v.cap ∧
    EndpointTerms.derivativeEnd m b ≤ v.endpoint)

def leaf {m : ℕ} (tbl : SmallTables (m+1)) (ord : OrdinaryTable (m+1))
    (crit : CriticalBank) (h : Hint) (b : Cell) : Bool :=
  if h.code%2=0 then smallFiniteChecks tbl ord crit ⟨h.code/2⟩ b else
    let v := unpack (h.code/2)
    support tbl ord crit v.hint b v.variance v.curvature &&
      panelParameters tbl v b &&
      profilesOK m v b

theorem covered {m : ℕ} (hm : 7≤m+1) (hn : m+1≤23)
    (tbl : SmallTables (m+1)) (ord : OrdinaryTable (m+1)) (crit : CriticalBank)
    (tree : Tree) (b : Cell) (ok : checks (leaf tbl ord crit) tree b=true) : SmallCovered m b := by
  intro w hz hv low center hc hw
  apply excludes _ tree ok hw
  intro h box hit within
  unfold leaf at hit
  split at hit
  · exact SmallCovered.of_finiteChecks hm hn tbl ord crit (.leaf (h.code/2)) box hit
      w hz hv low center hc within
  · let v := unpack (h.code/2)
    obtain ⟨both,score⟩ := Bool.and_eq_true_iff.mp hit
    obtain ⟨st,params⟩ := Bool.and_eq_true_iff.mp both
    obtain ⟨hV,hH⟩ := support_sound (by omega) hn tbl ord crit v.hint box v.variance v.curvature st
      w hz hv low center hc within
    obtain ⟨al,sl,cap,endpoint⟩ := of_decide_eq_true params
    have bound := w.smallFactor_sound (by omega) hz center hc box within al sl low hV hH
      (proposalFactor tbl v.hint)
    exact SmallFixed.excludes hm hn w hz center hc box within hH
      (bound.trans (Rat.cast_le.mpr cap)) endpoint (profiles_sound (by omega) score)

end Borcea.LowDegreeCover.Staged
