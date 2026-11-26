import Borcea.OrdinaryAngularGuard

namespace Borcea.FiniteExclusions.OrdinaryAngular

open FiniteCells OrdinaryRays

inductive Arc where
  | ends (lo hi : Endpoint)
  | split (left right : Arc)

def errorCap (p : TraceProfile) (I : Interval) (u b : ℚ) : ℚ :=
  p.ell*(b-u)^2/(2*I.lo^2)

def Arc.accepts (p : TraceProfile) (I : Interval) : Arc → ℚ → ℚ → Bool
  | .ends l r,u,b => endpointOK p I u l && endpointOK p I b r &&
      decide (u<b ∧ b≤1 ∧ 0≤p.ell ∧ endUpper p I u l+errorCap p I u b≤p.C ∧
        endUpper p I b r+errorCap p I u b≤p.C)
  | .split left right,u,b => left.accepts p I u ((u+b)/2) && right.accepts p I ((u+b)/2) b

theorem Arc.sound (p : TraceProfile) (I : Interval) (t : Arc) (u b : ℚ)
    (h : t.accepts p I u b) {a y v : ℝ} (ha : p.mark.Contains a) (hy : I.Contains y)
    (hv : (u:ℝ)≤v ∧ v≤(b:ℝ)) :
    score a y p.k p.d p.ell p.L (massExp p) v ≤ p.C := by
  induction t generalizing u b with
  | ends l r =>
    obtain ⟨hends,hsc⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hends
    obtain ⟨hd,hpd,hp2,hL,hI,_,_,hA,_,_,_,_⟩ := of_decide_eq_true hl
    obtain ⟨hub,hb,hℓ,eL,eR⟩ := of_decide_eq_true hsc
    have IL : 0<(I.lo:ℝ) := by exact_mod_cast hI
    have yPos := IL.trans_le hy.1
    have hℓ' : 0≤(p.ell:ℝ) := by exact_mod_cast hℓ
    have E : (errorCap p I u b:ℝ)=(p.ell:ℝ)*((b:ℝ)-u)^2/(2*(I.lo:ℝ)^2) := by
      unfold errorCap; push_cast; rfl
    have eL' := (Rat.cast_le (K:=ℝ)).mpr eL
    have eR' := (Rat.cast_le (K:=ℝ)).mpr eR
    push_cast only [Rat.cast_add] at eL' eR'
    apply score_between_nodes ((show 0≤(p.mark.lo:ℝ) by exact_mod_cast hA).trans ha.1) yPos
      hℓ' (by exact_mod_cast hL) (by dsimp [massExp]; positivity)
      (by dsimp [massExp]; rw [div_le_iff₀ (show (0:ℝ)<p.den by exact_mod_cast hd)]; exact_mod_cast hp2)
      (by exact_mod_cast hub) hv.1 hv.2 (by exact_mod_cast hb) (E:=(errorCap p I u b:ℝ))
    · exact (endpoint_sound p I u l ha hy hl).trans (le_sub_iff_add_le.mpr eL')
    · exact (endpoint_sound p I b r ha hy hr).trans (le_sub_iff_add_le.mpr eR')
    · rw [E]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      gcongr
      exact hy.1
  | split left right il ir =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    rcases le_total v (((u+b)/2:ℚ):ℝ) with hv' | hv'
    · exact il _ _ hl ⟨hv.1,hv'⟩
    · exact ir _ _ hr ⟨hv',hv.2⟩

inductive RadialCover where
  | empty (guard : Guard)
  | full (arc : Arc)
  | guarded (guard : Guard) (arc : Arc)
  | split (left right : RadialCover)

def RadialCover.accepts (p : TraceProfile) : RadialCover → Interval → Bool
  | .empty g,I => guardOK p I g && decide (1≤g.node)
  | .full arc,I => arc.accepts p I (-1) 1
  | .guarded g arc,I => guardOK p I g && arc.accepts p I g.node 1
  | .split lo hi,I => lo.accepts p I.left && hi.accepts p I.right

theorem RadialCover.sound (p : TraceProfile) (t : RadialCover) (I : Interval) (ht : t.accepts p I)
    {a y v : ℝ} (ha : p.mark.Contains a) (hy : I.Contains y)
    (hv : (-1:ℝ)≤v ∧ v≤1) (hB : BudgetAt p a y v) :
    score a y p.k p.d p.ell p.L (massExp p) v ≤ p.C := by
  induction t generalizing I with
  | empty g =>
    obtain ⟨hg,h1⟩ := Bool.and_eq_true_iff.mp ht
    have node1 : (1:ℝ)≤g.node := by exact_mod_cast (of_decide_eq_true h1 : 1≤g.node)
    exact False.elim ((guard_sound p I g hg ha hy hB).not_ge (hv.2.trans node1))
  | full arc =>
    exact arc.sound p I _ _ ht ha hy (by simpa using hv)
  | guarded g arc =>
    obtain ⟨hg,hc⟩ := Bool.and_eq_true_iff.mp ht
    exact arc.sound p I _ _ hc ha hy ⟨(guard_sound p I g hg ha hy hB).le,by simpa using hv.2⟩
  | split left right il ir =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ht
    rcases Interval.cover hy with bl | br
    · exact il _ hl bl
    · exact ir _ hr br

end Borcea.FiniteExclusions.OrdinaryAngular
