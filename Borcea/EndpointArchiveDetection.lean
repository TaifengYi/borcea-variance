import Borcea.EndpointArchiveWindow
import Borcea.EndpointExteriorArchiveBudgets
import Borcea.EndpointExteriorCollisionPhysical
import Borcea.EndpointExteriorLinearCollision
import Borcea.EndpointExteriorArchivedLinear

namespace Borcea.ArchiveSymbol

def SymbolRow.radiusQ (row : SymbolRow) : ℚ := row.radiusUnits/(scale:ℚ)
def SymbolRow.centerQ (row : SymbolRow) : ℚ := row.centerUnits/(scale:ℚ)
def marginQ (p : ℕ) : ℚ := marginUnits p/(scale:ℚ)
@[simp, norm_cast] theorem cast_radiusQ (row : SymbolRow) : (row.radiusQ:ℝ)=row.radius := by
  simp [SymbolRow.radiusQ,SymbolRow.radius]
@[simp, norm_cast] theorem cast_centerQ (row : SymbolRow) : (row.centerQ:ℝ)=row.center := by
  simp [SymbolRow.centerQ,SymbolRow.center]
@[simp, norm_cast] theorem cast_marginQ (p : ℕ) : (marginQ p:ℝ)=margin p := by simp [marginQ,margin]
theorem margin_pos (p : ℕ) : 0<margin p := by
  unfold margin marginUnits; split_ifs <;> norm_num [scale]

namespace Window

def passWithFloor (w : Window ℚ) (row : ℕ → SymbolRow) (ε : ℚ) (p : ℕ) (floor : ℚ) : Bool :=
  decide (p<2 ∨ w.cap<w.rlo p) ||
    (decide (0<w.hlo p) && (decide (w.xU p<0) ||
      (decide (0<1-((p:ℚ)-1)*w.yu*w.ik p) &&
        costOK (row p).radiusQ (row p).centerQ floor (w.argU p) (w.xU p) (w.deltaU p) ε)))

def pass (w : Window ℚ) (row : ℕ → SymbolRow) (ε : ℚ) (p : ℕ) : Bool :=
  w.passWithFloor row ε p (marginQ p)

def admissible (w : Window ℚ) : Bool :=
  w.valid && decide (w.tau*(1-w.yu)>w.yu ∧ w.tau≤11/20 ∧ w.ku*w.cap<391 ∧ 6*w.cap*w.yu≤1)

def acceptedWithFloor (w : Window ℚ) (row : ℕ → SymbolRow) (ε : ℚ) (floors : ℕ→ℚ) : Bool :=
  w.admissible && (List.range 391).all (fun p => w.passWithFloor row ε p (floors p))

def accepted (w : Window ℚ) (row : ℕ → SymbolRow) (ε : ℚ) : Bool :=
  w.admissible && (List.range 391).all (fun p => w.pass row ε p)

/-- Once p exceeds the count cap the physical interval has no feasible point. -/
theorem accepted_of_prefix (w : Window ℚ) (row : ℕ → SymbolRow) (ε : ℚ) (stop : ℕ)
    (ha : w.admissible=true) (hk : 0<w.ku) (hb : w.ku*w.cap<stop)
    (hp : (List.range stop).all (fun p => w.pass row ε p)=true) : w.accepted row ε=true := by
  rw [accepted,Bool.and_eq_true]
  refine ⟨ha,List.all_eq_true.mpr ?_⟩
  intro p _
  by_cases h : p<stop
  · exact List.all_eq_true.mp hp p (List.mem_range.mpr h)
  · have he : (stop:ℚ)≤p := by exact_mod_cast (Nat.le_of_not_gt h)
    have hcap : w.cap<w.rlo p := (lt_div_iff₀ hk).mpr (by linarith only [hb,he])
    simp [pass,passWithFloor,hcap]

/-- Supplies the two checked symbol constants used by a scalar cell. -/
def SymbolReceipt (p : ℕ) (r : SymbolRow) : Prop :=
  ∃ q : SymbolRow, q.good p=true ∧ q.radiusUnits=r.radiusUnits ∧ q.centerUnits=r.centerUnits

/-- Positive-real data on the closed disk at a prescribed scalar floor. -/
structure Disk (p : ℕ) (r : SymbolRow) (η : ℚ) : Prop where
  radius : 1<r.radius
  center : 1<r.center
  positive : 0<(η:ℝ)
  bound : ∀ H : ℕ, 5*p≤H+2 → ∀ z : ℂ, ‖z‖≤r.radius →
    (η:ℝ) ≤ (((r.center:ℂ)-z)*endpointBetaRow H p 0 (-((H:ℂ)+2)*z/(p:ℂ))).re

theorem SymbolReceipt.disk {p : ℕ} (hp : 0<p) {r : SymbolRow} (h : SymbolReceipt p r) :
    Disk p r (marginQ p) := by
  obtain ⟨q,hq,hr,hc⟩ := h
  have hR : q.radius=r.radius := by simp [SymbolRow.radius,hr]
  have hC : q.center=r.center := by simp [SymbolRow.center,hc]
  have hcst := SymbolRow.one_lt_constants hq
  refine ⟨hR ▸ hcst.1,hC ▸ hcst.2,by simpa using margin_pos p,?_⟩
  intro H hB z hz
  rw [cast_marginQ,←hC]
  exact SymbolRow.sound hp hB hq z (hR.symm ▸ hz)

private theorem exclude_large_count {w : Window ℚ} {K y h r x a T : ℝ} {n H p : ℕ}
    (wsh : w.real.Shape) (hf : w.real.Feasible K y h r x)
    (d : Fin H → ℂ) (u : ℂ) (row : ℕ→SymbolRow) (ε : ℚ) (hε : 0≤(ε:ℝ))
    (hp : 2≤p) (hH : 0<H) (hB : 5*p≤H+2) {η : ℚ} (disk : Disk p (row p) η)
    (hpass : w.passWithFloor row ε p η=true) (hN : (0:ℝ)<n) (ha : 0<a) (hT : 0<T)
    (hc : (H:ℝ)+p+1=n) (hK : K=(n:ℝ)/a) (hy : y=1/a) (hh : h=(H:ℝ)/n)
    (hr : r=(p:ℝ)/K) (hx : x=(∑ j,‖d j‖)/(H:ℝ)) (hτ : (w.tau:ℝ)=1/T)
    (hu : ‖u‖≤a) (hd : ∀ j, ‖d j‖≤1+a/T)
    (habs : ‖∑ l∈Finset.range (H+1),betaSymmetric d l/(H.choose l:ℂ)*endpointBetaRow H p l u‖≤ε) : False := by
  have hpr : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  have hHr : (0:ℝ)<H := by exact_mod_cast hH
  have hK0 : 0<K := hK ▸ div_pos hN ha
  have hh0 : 0<h := hh ▸ div_pos hHr hN
  have hy0 : 0≤y := hy ▸ by positivity
  have hiN : y/K=1/n := by rw [hK,hy]; field_simp
  have hgeo : h=1-((p:ℝ)+1)*y/K := by
    rw [mul_div_assoc,hiN,hh]; field_simp; linarith only [hc]
  obtain ⟨hi,hrlo,hrhi,hhlo,hhhi⟩ := hf.geometry wsh p hpr hr hgeo
  have hcap := hf.r_le_cap wsh
  have hposs : ¬(p<2 ∨ w.cap<w.rlo p) := by
    rintro (ha|ha); omega
    have hac : w.real.cap<w.real.rlo p := by rw [←cast_cap,←cast_rlo]; exact_mod_cast ha
    linarith only [hac,hrlo,hcap]
  simp only [passWithFloor,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hpass
  obtain ⟨hlq,hal⟩ := hpass.resolve_left hposs
  have hlr : 0<w.real.hlo p := by rw [←cast_hlo]; exact_mod_cast hlq
  have hxU := hf.x_le wsh p hlr hrlo hhlo hhhi
  have hnX : ¬w.xU p<0 := by
    intro h
    have h' : w.real.xU p<0 := by rw [←cast_xU]; exact_mod_cast h
    linarith only [h',hxU,hf.x0]
  obtain ⟨hdenq,hOK⟩ := hal.resolve_left hnX
  have hden : 0<1-((p:ℝ)-1)*w.real.yu*w.real.ik p := by
    rw [←cast_ik]
    change 0<1-((p:ℝ)-1)*(w.yu:ℝ)*(w.ik p:ℝ)
    exact_mod_cast hdenq
  have harg := hf.arg_le wsh p (by exact_mod_cast (show 1≤p by omega)) hi hrhi hden
  have hearg : 1-((p:ℝ)-1)*y/K=((H:ℝ)+2)/n := by
    rw [mul_div_assoc,hiN]; field_simp; linarith only [hc]
  rw [hearg,hr,hK] at harg
  have hS : (p:ℝ)*‖u‖/((H:ℝ)+2) ≤ w.argU p := by
    rw [cast_argU]
    apply le_trans _ harg
    have he : (p:ℝ)/((n:ℝ)/a)/(((H:ℝ)+2)/n)=(p:ℝ)*a/((H:ℝ)+2) := by field_simp
    rw [he]; gcongr
  let A := min (∑ j,‖d j‖) (1+a/T)
  have hA : 0≤A := le_min (Finset.sum_nonneg (fun j _ => norm_nonneg _)) (by positivity)
  have hdA (i : Fin H) : ‖d i‖≤A := le_min (Finset.single_le_sum (fun j _ => norm_nonneg (d j))
    (Finset.mem_univ i)) (hd i)
  have hI : y/(K*h)=1/(H:ℝ) := by rw [hy,hK,hh]; field_simp
  have hAI : ((w.real.tau)+y)/(K*h)=(1+a/T)/(H:ℝ) := by
    dsimp [real]; rw [hτ,hy,hK,hh]; field_simp; ring
  have hAm : A/(H:ℝ)≤min x ((w.real.tau+y)/(K*h)) := by
    rw [hAI,hx]; apply le_min <;> apply div_le_div_of_nonneg_right _ hHr.le
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hdelta := hf.delta_le wsh p hi hhlo hlr hxU
  have hD : x*(x+A)/(H:ℝ) ≤ w.deltaU p := by
    rw [cast_deltaU]
    apply le_trans _ hdelta
    rw [hI]
    have h := mul_le_mul_of_nonneg_left (add_le_add_left hAm (x/H)) hf.x0
    convert h using 1 <;> ring
  let U : ℝ := 1-(w.argU p:ℝ)/(row p).radius
  let V : ℝ := 1-(w.argU p:ℝ)/(row p).center
  have hR := disk.radius
  have hC := disk.center
  have hk := costOK_sound hOK (by simpa using (zero_lt_one.trans hR))
    (by simpa using (zero_lt_one.trans hC)) disk.positive hε hf.x0
    (by simpa using hxU) (show 0≤x*(x+A)/(H:ℝ) by positivity [hf.x0]) hD (I:=‖∑ l∈Finset.range (H+1),
      betaSymmetric d l/(H.choose l:ℂ)*endpointBetaRow H p l u‖) (L:=‖endpointBetaRow H p 0 u‖)
  apply (not_lt_of_ge habs) (hk ?_)
  simp only [cast_radiusQ,cast_centerQ,cast_marginQ]
  intro hU hU1 hV hxU' hxV'
  change 0<U at hU
  change 0<V at hV
  have hmulR : (w.argU p:ℝ)≤(row p).radius*(1-U) := by dsimp [U]; field_simp; linarith
  have hmulC : (w.argU p:ℝ)≤(row p).center*(1-V) := by dsimp [V]; field_simp; linarith
  have hz := endpointBeta_archived_collision hH (by omega : 0<p) d u hA hdA
    (zero_lt_one.trans hR) (zero_lt_one.trans hC) disk.positive hU hU1 hV hS hmulR hmulC
    (disk.bound H hB)
  dsimp only at hz
  rw [←hx] at hz
  obtain ⟨hl,ha',hb'⟩ := hz hxU' hxV'
  refine ⟨hl,ha',?_⟩
  change _*(lowerVal (x/U) (x/V)-_*curvature (x/U) (x/V) U V)≤_
  have he0 : 0≤x/U := div_nonneg hf.x0 hU.le
  have he1 : x/U<1 := (div_lt_one hU).mpr hxU'
  have hg1 : x/V<1 := (div_lt_one hV).mpr hxV'
  rw [←curvature_eq he0 he1 hg1 hU hV]
  exact hb'

/-- A cell passing the signed-collision certificates excludes the original
physical violation. Only the normalized signed drift still enters as input. -/
theorem excludeWithFloor {w : Window ℚ} (row : ℕ→SymbolRow) (ε : ℚ) (floors : ℕ→ℚ)
    (rowGood : ∀ p, 2≤p → p≤390 → w.rlo p≤w.cap → Disk p (row p) (floors p))
    (hok : w.acceptedWithFloor row ε floors=true)
    {n : ℕ} (hn : 300≤n) {z : Fin n→ℂ} {i : Fin n} {a : ℝ} (V : EndpointViolation z i a)
    (ha6 : 6≤a) (hlin : 20*a≤n ∨ ((22/5)*a≤n ∧ w.tau≤2/5))
    (hkl : (w.kl:ℝ)≤(n:ℝ)/a) (hku : (n:ℝ)/a≤w.ku)
    (hyl : (w.yl:ℝ)≤1/a) (hyu : 1/a≤w.yu)
    (hD : ((rootPoly z).derivative.roots.map (fun q => (((a:ℂ)-q)⁻¹).re)).sum*a/(n:ℝ)≤w.drift)
    (hε : Real.exp (1-a)≤(ε:ℝ)) : False := by
  simp only [acceptedWithFloor,admissible,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hok
  obtain ⟨⟨hw,hcut,hsmall,hcap,hbeta⟩,hchecks⟩ := hok
  have hsh := valid_shape hw
  let K := (n:ℝ)/a
  let y := 1/a
  let τ := (w.tau:ℝ)
  let T := 1/τ
  let M := ((rootPoly z).derivative.roots.map (fun q => (((a:ℂ)-q)⁻¹).re)).sum
  have hN : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have ha := V.radius_pos
  have hK0 : 0<K := div_pos hN ha
  have hy0 : 0<y := one_div_pos.mpr ha
  have htau : 0<τ := hy0.trans_le (hyu.trans hsh.tau.le)
  have hT : 0<T := one_div_pos.mpr htau
  have hτ : τ=1/T := by dsimp [T]; field_simp
  have hυ : τ≤11/20 := by
    have hh : (w.tau:ℝ)≤((11/20:ℚ):ℝ) := Rat.cast_le.mpr hsmall
    norm_num at hh
    exact hh
  have hT20 : 20/11≤T := by change _≤1/τ; rw [le_div_iff₀ htau]; linarith only [hυ]
  have hyτ : y<τ := hyu.trans_lt hsh.tau
  have hgap' : y<τ*(1-y) := by
    have hh : (w.yu:ℝ)<τ*(1-w.yu) := by dsimp [τ]; exact_mod_cast hcut
    linarith only [hh,hyu,mul_le_mul_of_nonneg_left hyu htau.le]
  have hgap : 1<a-T := by
    rw [hτ] at hgap'; dsimp only [y] at hgap'
    field_simp at hgap'
    linarith
  obtain ⟨H,p,d,u,hc,hu,hunsigned,habs,hd,hsigned⟩ := V.betaWitnessSignedWithMax (by omega) hT
  have hHr : 0<H := by
    by_contra! h
    obtain rfl : H=0 := by omega
    have pp : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
    have hc' : (p:ℝ)+1=n := by exact_mod_cast (show p+1=n by omega)
    simp at hunsigned
    linarith only [hunsigned,hc',mul_lt_mul_of_pos_left hgap pp]
  have hc' : (H:ℝ)+p+1=n := by exact_mod_cast hc
  let h := (H:ℝ)/n
  let r := (p:ℝ)/K
  let x := (∑ j,‖d j‖)/(H:ℝ)
  have hH : (0:ℝ)<H := by exact_mod_cast hHr
  have hh0 : 0≤h := by dsimp [h]; positivity
  have hr0 : 0≤r := by dsimp [r]; positivity
  have hx0 : 0≤x := by dsimp [x]; positivity
  have hr : r=(p:ℝ)*a/n := by dsimp [r,K]; field_simp
  have hry : r*y=(p:ℝ)/n := by dsimp [y]; rw [hr]; field_simp
  have hDu : M*a/(n:ℝ)≤w.real.drift := hD
  have hpol := exterior_archive_budgets (by omega : 0<n) hHr
    (Finset.sum_nonneg (s:=Finset.univ) (fun j _ => norm_nonneg (d j))) hT (by linarith : 1≤a)
    (by linarith : T<a) hc hunsigned (hsigned (by linarith) (by linarith))
  dsimp only at hpol
  rw [←hr,←hτ] at hpol
  change h*x ≤ τ*(1-r)+(p:ℝ)/n ∧
      (1-y)*h*x≤(τ-y)*(h-r)+(M*a/n)*y ∧ r≤(1+(M*a/n)*y/(τ-y))/(1+y) at hpol
  have hf : w.real.Feasible K y h r x := by
    refine ⟨hkl,hku,hyl,hyu,hh0,hx0,hr0,?_,?_,?_⟩
    · change h*x≤τ*(1-r)+r*y
      rw [hry]; exact hpol.1
    · change _≤(τ-y)*(h-r)+w.real.drift*y
      exact hpol.2.1.trans (add_le_add_right (mul_le_mul_of_nonneg_right hDu hy0.le) _)
    · apply hpol.2.2.trans
      change _≤(1+w.real.drift*y/(τ-y))/(1+y)
      exact div_le_div_of_nonneg_right (add_le_add_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hDu hy0.le) (sub_nonneg.mpr hyτ.le)) _)
        (by linarith only [hy0] : 0≤1+y)
  have hrcap := hf.r_le_cap hsh
  have hcap0 := hr0.trans hrcap
  have hmax : p≤390 := by
    have hlim : (w.ku:ℝ)*w.real.cap<391 := by rw [←cast_cap]; exact_mod_cast hcap
    have he : K*r=p := by dsimp [r]; field_simp
    have hh := mul_le_mul hku hrcap hr0 (hK0.le.trans hku)
    rw [he] at hh
    have hn' : p<391 := by exact_mod_cast (show (p:ℝ)<391 by linarith only [hh,hlim])
    omega
  by_cases hp : p≤1
  · rcases hlin with hk20 | ⟨hk,ht⟩
    · exact endpointBeta_linear_collision_exclusion hn hp ha6 hk20 hT20 (by linarith)
        hc hu hunsigned hd habs
    · have ht' : (w.tau:ℝ)≤((2/5:ℚ):ℝ) := Rat.cast_le.mpr ht
      norm_num at ht'
      have ht2 : (5/2:ℝ)≤T := by
        change _≤1/τ; rw [le_div_iff₀ htau]; dsimp [τ]; linarith only [ht']
      exact endpointBeta_linear_exclusion_low_ratio hn hp ha6 hk ht2 (by linarith) hc hu hunsigned habs
  have hp2 : 2≤p := by omega
  have hB : 5*p≤H+2 := by
    have hh : 6*w.real.cap*(w.yu:ℝ)≤1 := by rw [←cast_cap]; exact_mod_cast hbeta
    have h1 := mul_le_mul hrcap hyu hy0.le hcap0
    rw [hry] at h1
    have h6 : 6*(p:ℝ)/(n:ℝ) ≤ 1 := by
      calc
        _ = 6*((p:ℝ)/(n:ℝ)) := by ring
        _ ≤ 6*(w.real.cap*(w.yu:ℝ)) := by gcongr
        _ ≤ 1 := by linarith only [hh]
    have hnat : 6*p≤n := by exact_mod_cast (show 6*(p:ℝ)≤n by linarith only [(div_le_iff₀ hN).mp h6])
    omega
  have hrc : w.rlo p≤w.cap := by
    have hlow : w.real.rlo p≤r := div_le_div_of_nonneg_left (Nat.cast_nonneg p) hK0 hku
    have h' := hlow.trans hrcap
    rw [←cast_rlo,←cast_cap] at h'
    exact_mod_cast h'
  exact exclude_large_count hsh hf d u row ε ((Real.exp_pos _).le.trans hε)
    hp2 hHr hB (rowGood p hp2 hmax hrc) (hchecks p (List.mem_range.mpr (by omega))) hN ha hT
    hc' rfl rfl rfl rfl rfl hτ hu hd (habs.trans hε)

/-- The canonical symbol bank supplies the original five count-band margins. -/
theorem exclude {w : Window ℚ} (row : ℕ→SymbolRow) (ε : ℚ)
    (rowGood : ∀ p, 2≤p → p≤390 → w.rlo p≤w.cap → SymbolReceipt p (row p))
    (hok : w.accepted row ε=true)
    {n : ℕ} (hn : 300≤n) {z : Fin n→ℂ} {i : Fin n} {a : ℝ} (V : EndpointViolation z i a)
    (ha6 : 6≤a) (hlin : 20*a≤n ∨ ((22/5)*a≤n ∧ w.tau≤2/5))
    (hkl : (w.kl:ℝ)≤(n:ℝ)/a) (hku : (n:ℝ)/a≤w.ku)
    (hyl : (w.yl:ℝ)≤1/a) (hyu : 1/a≤w.yu)
    (hD : ((rootPoly z).derivative.roots.map (fun q => (((a:ℂ)-q)⁻¹).re)).sum*a/(n:ℝ)≤w.drift)
    (hε : Real.exp (1-a)≤(ε:ℝ)) : False :=
  excludeWithFloor row ε marginQ (fun p hp hu h => (rowGood p hp hu h).disk (by omega))
    hok hn V ha6 hlin hkl hku hyl hyu hD hε

end Window
end Borcea.ArchiveSymbol


