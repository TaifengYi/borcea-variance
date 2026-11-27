import Borcea.EndpointHighDriftBoundary
import Borcea.EndpointMediumPrefix

namespace Borcea.HighDrift
open BorceaVariance MediumShape FiniteCells MeasureTheory

theorem ratio_energy {m : ℕ} (hm : 0<m) (q : Fin m → ℂ) {a s ρ : ℝ}
    (hs : 0<s) (he : secondMoment q=s) (hρ : (mean q).re=ρ*a*s) :
    ρ^2*a^2*s ≤ 1 := by
  have H : ‖mean q‖^2≤s := he ▸ sub_nonneg.mp (centeredVariance_nonneg hm q)
  have re : (mean q).re^2≤‖mean q‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply];nlinarith only [sq_nonneg (mean q).im]
  rw [hρ] at re
  apply (mul_le_mul_iff_left₀ hs).mp
  nlinarith only [re,H]

theorem leaf_excludes {m : ℕ} (hm : 0<m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {s ρ j : ℝ} (hs : s=secondMoment (reciprocalFamily a ζ)) (hs0 : 0<s) (hs1 : s≤1)
    (hρ : (mean (reciprocalFamily a ζ)).re=ρ*a*s)
    (hj : j≤2*(1+a)*ρ) (hj0 : 0≤j) (hmean : ‖mean (reciprocalFamily a ζ)‖^2≤2*ρ*s)
    (ray : Ray (reciprocalFamily a ζ) a ((m:ℝ)*s) ρ j)
    {b : Slab} {q : Coupon} {C : ℚ} (ctl : controls b q)
    (hprice : full (b.box.frame q.trial) (stop q) (stop q)+C+integralPrice (b.box.frame q.trial) q.panels q.top<1)
    (hb : fits b a s ρ m j (∏k,‖(a:ℂ)-ζ k‖))
    (terminal : (secondFloor b.box q.trial:ℝ)≤s → ‖mean (reciprocalFamily a ζ)‖≤(q.mean:ℝ) →
      0≤(stop q:ℝ) → (stop q:ℝ)≤1 →
      ‖mean (reciprocalFamily a ζ)‖*((m:ℝ)*‖(rootPoly z).eval ((a*(1-(stop q:ℝ)):ℝ):ℂ)‖/
        ‖(rootPoly z).derivative.eval (z i)‖) ≤ (C:ℝ)) : False := by
  obtain ⟨hm0,ha0,hp0,dl,tp,tn,mn,mu⟩ := ctl
  let fam := reciprocalFamily a ζ
  let W := (m:ℝ)*s
  let H : ℝ := stop q
  let f := b.box.frame q.trial
  have hb' := hb.1
  have mp : 0<(m:ℝ) := by exact_mod_cast hm
  have pr : (0:ℝ)≤b.box.ratio.lo := by exact_mod_cast hp0
  have P := pr.trans (hb'.ratio.1.trans hb'.ratio.2)
  have Np : (0:ℝ)<q.panels := by exact_mod_cast tp.trans_le tn
  have hp : 0<H := by dsimp only [H,stop,node];push_cast;apply sq_pos_of_pos;exact div_pos (by exact_mod_cast tp) Np
  have h1 : H≤1 := by
    dsimp only [H,stop,node];push_cast;exact (pow_le_pow_left₀ (by positivity : 0≤(q.top:ℝ)/q.panels)
      ((div_le_one Np).mpr (by exact_mod_cast tn)) 2).trans (by norm_num)
  have floors := frame_floors hm v ζ hζ hs hρ hj b.box hb' q.trial P
  have frame := frame_encloses b.box q.trial hb' (by exact_mod_cast ha0) (by exact_mod_cast hm0.le) hs0.le hj0 floors
  have hi := prefix_integral ray f frame q.panels q.top tp tn
  have hf := (panel_encloses ray f frame (stop q) (stop q) hp.le le_rfl le_rfl hp h1).1
  have mh : ‖mean fam‖≤(q.mean:ℝ) := by
    rcases mu with eq|rhs
    · rw [eq,Rat.cast_one];exact QuadraticTangZhang.norm_meanComplex_le_one hm fam (by change secondMoment (reciprocalFamily a ζ)≤1; rw [←hs];exact hs1)
    · apply (sq_le_sq₀ (norm_nonneg _) (by exact_mod_cast mn)).mp
      apply hmean.trans
      have e := mul_le_mul hb'.ratio.2 hb'.second.2 hs0.le P
      have cap : 2*(b.box.ratio.hi:ℝ)*b.box.second.hi≤(q.mean:ℝ)^2 := by exact_mod_cast rhs
      linarith only [e,cap]
  have hcost := terminal floors.1 mh hp.le h1
  let x := a*(1-H)
  let Q := ‖(rootPoly z).derivative.eval (z i)‖
  let M := (m:ℝ)*‖(rootPoly z).eval (x:ℂ)‖/Q
  have Qp : 0<Q := norm_pos_iff.mpr v.simple
  have hM : (m:ℝ)*‖(rootPoly z).eval ((a-a*H:ℝ):ℂ)‖≤Q*M := by
    rw [show a-a*H=x by dsimp only [x];ring]
    dsimp only [M];field_simp [Qp.ne'] <;> rfl
  have he := v.shifted_primitive_determinant hm ζ hζ (mul_nonneg v.radius_pos.le hp.le) hM
  change 1≤‖originProduct fam (a*H) 1‖+‖mean fam‖*M+(a*H)^2*(∫t in (0:ℝ)..1,t*directMajorant fam (a*H) t) at he
  rw [show originProduct fam (a*H) 1=originProduct fam a H by simp [originProduct,QuadraticTangZhang.originProduct,Complex.ofReal_mul]] at he
  have hn := (Rat.cast_lt (K:=ℝ)).mpr hprice
  push_cast at hn
  exact hn.not_ge (he.trans (add_le_add (add_le_add hf hcost) hi))

theorem receipt_excludes {m : ℕ} (hm : 0<m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {s ρ j : ℝ} (hs : s=secondMoment (reciprocalFamily a ζ)) (hs0 : 0<s) (hs1 : s≤1)
    (hρ : (mean (reciprocalFamily a ζ)).re=ρ*a*s)
    (hj : j≤2*(1+a)*ρ) (hj0 : 0≤j) (hmean : ‖mean (reciprocalFamily a ζ)‖^2≤2*ρ*s)
    (hdev : a*s/4≤(∑ k, |‖z k‖-1|)/((m:ℝ)+1))
    (ray : Ray (reciprocalFamily a ζ) a ((m:ℝ)*s) ρ j)
    {b : Slab} (proof : Check b) (hb : fits b a s ρ m j (∏k,‖(a:ℂ)-ζ k‖)) : False := by
  induction proof with
  | void b u hp h =>
    have floors := frame_floors hm v ζ hζ hs hρ hj b.box hb.1 u (by exact_mod_cast hp)
    rcases of_decide_eq_true h with lo|ang
    · exact ((Rat.cast_lt (K:=ℝ)).mpr lo).not_ge (floors.1.trans hb.1.second.2)
    · exact ((Rat.cast_lt (K:=ℝ)).mpr ang).not_ge (hb.1.angle.1.trans floors.2)
  | energy b u p lo bound =>
    have hpr : (0:ℝ)≤b.box.ratio.lo := by exact_mod_cast p
    have har : (0:ℝ)≤b.box.radius.lo := by exact_mod_cast lo
    have floors := frame_floors hm v ζ hζ hs hρ hj b.box hb.1 u (hpr.trans (hb.1.ratio.1.trans hb.1.ratio.2))
    have p2 := pow_le_pow_left₀ hpr hb.1.ratio.1 2
    have a2 := pow_le_pow_left₀ har hb.1.radius.1 2
    have t := mul_le_mul_of_nonneg_right (mul_le_mul p2 a2 (sq_nonneg _) (sq_nonneg _)) hs0.le
    have f := mul_le_mul_of_nonneg_left floors.1 (mul_nonneg (sq_nonneg (b.box.ratio.lo:ℝ)) (sq_nonneg (b.box.radius.lo:ℝ)))
    have h := (Rat.cast_lt (K:=ℝ)).mpr bound;push_cast at h
    linarith only [h,t,f,ratio_energy hm _ hs0 hs.symm hρ]
  | splitBox b d t _ _ lh rh =>
    obtain ⟨H,HD⟩ := hb
    rcases contains_split H d t with x|x
    · exact lh ⟨x,HD⟩
    · exact rh ⟨x,HD⟩
  | splitD b t _ _ lh rh =>
    obtain ⟨H,dl,du⟩ := hb
    rcases le_total (∏k,‖(a:ℂ)-ζ k‖) (t:ℝ) with d|d
    · exact lh ⟨H,dl,Or.inr d⟩
    · exact rh ⟨H,d,du⟩
  | ok b q ctl grd hprice =>
    apply leaf_excludes hm v ζ hζ hs hs0 hs1 hρ hj hj0 hmean ray ctl hprice hb
    intro floors mh hp h1
    exact shift_cost_sound hm v ζ hζ hs hρ b q hb floors hdev mh
      (by exact_mod_cast ctl.2.2.2.2.2.2.1) (by exact_mod_cast ctl.1)
      (by exact_mod_cast ctl.2.2.1) (by exact_mod_cast ctl.2.2.2.1) hp h1 grd

theorem exclude_high_window_of_cover {m : ℕ} (hm : 0<m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 38/100≤a) (hA : a≤9/4) (dr : Interval) (hd : dr.Contains (m:ℝ))
    (hr : 7/20*a*secondMoment (reciprocalFamily a ζ)≤(mean (reciprocalFamily a ζ)).re)
    (hdev : a*secondMoment (reciprocalFamily a ζ)/4≤(∑ k, |‖z k‖-1|)/((m:ℝ)+1))
    (cover : ∀ (s ρ j D : ℝ), fits ⟨⟨⟨19/50,9/4⟩,⟨0,1⟩,⟨7/20,4⟩,dr,⟨0,1⟩⟩,1,0⟩ a s ρ m j D → ∃ c, Check c ∧ fits c a s ρ m j D) : False := by
  obtain ⟨ρ,j,ray,hs,hs1,hj,hj1,cap,hρ,meanb⟩ := physical_ray hm v ζ hζ hA
  let s := secondMoment (reciprocalFamily a ζ)
  have ap := v.radius_pos
  have rp : 7/20≤ρ := by
    rw [hρ] at hr
    exact (mul_le_mul_iff_left₀ (mul_pos ap hs)).mp (by nlinarith only [hr])
  have ru : ρ≤4 := by
    by_contra! bad
    have el := ratio_energy hm _ hs rfl hρ
    have flo := v.floor;rw [←hζ,v.mark_eq] at flo
    have sf : 1/(1+a)^2≤s := by
      simpa [s,secondMoment,QuadraticTangZhang.secondMoment,reciprocalFamily,List.sum_ofFn,
        Function.comp_def,Complex.normSq_eq_norm_sq,dist_eq_norm,←inv_pow] using flo
    have k1 := (div_le_iff₀ (sq_pos_of_pos (by positivity : 0<1+a))).mp sf
    have k2 := pow_le_pow_left₀ (by positivity : 0≤1+a) (by linarith only [ha] : 1+a≤4*a) 2
    have k3 := pow_lt_pow_left₀ bad (by norm_num : (0:ℝ)≤4) (by decide : (2:ℕ)≠0)
    change ρ^2*a^2*s≤1 at el
    nlinarith only [k1,mul_le_mul_of_nonneg_right k2 hs.le,mul_lt_mul_of_pos_right k3 (mul_pos (sq_pos_of_pos ap) hs),el]
  have hD : 1≤∏k,‖(a:ℂ)-ζ k‖ := by
    apply Finset.one_le_prod;intro k _
    have hf : ζ k∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    simpa only [v.mark_eq,dist_eq_norm] using (v.outside _ (Polynomial.isRoot_of_mem_roots hf)).le
  obtain ⟨c, cert, hc⟩ := cover s ρ j (∏ k, ‖(a:ℂ)-ζ k‖) (by
    refine ⟨⟨?_,?_,?_,hd,?_⟩,?_,Or.inl rfl⟩
    · norm_num [Interval.Contains]; exact ⟨by linarith only [ha],hA⟩
    · simpa [Interval.Contains] using And.intro hs.le hs1
    · simpa [Interval.Contains] using And.intro rp ru
    · simpa [Interval.Contains] using And.intro hj hj1
    · simpa using hD)
  exact receipt_excludes hm v ζ hζ rfl hs hs1 hρ cap hj meanb hdev ray cert hc

theorem exclude_high_window {m : ℕ} (hm : 0<m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 38/100≤a) (hA : a≤9/4) (dr : Interval) (hd : dr.Contains (m:ℝ))
    (hr : 7/20*a*secondMoment (reciprocalFamily a ζ)≤(mean (reciprocalFamily a ζ)).re)
    (hdev : a*secondMoment (reciprocalFamily a ζ)/4≤(∑ k, |‖z k‖-1|)/((m:ℝ)+1))
    (cert : Check ⟨⟨⟨19/50,9/4⟩,⟨0,1⟩,⟨7/20,4⟩,dr,⟨0,1⟩⟩,1,0⟩) : False :=
  exclude_high_window_of_cover hm v ζ hζ ha hA dr hd hr hdev (fun _ _ _ _ h => ⟨_, cert, h⟩)

end Borcea.HighDrift
