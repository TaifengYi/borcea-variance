import Borcea.OrdinaryTablePhysical

namespace Borcea.LowDegreeCover.OrdinaryCache

open FiniteCells FiniteExclusions.OrdinaryAngular

def signature (p : TraceProfile) : List ℚ :=
  [p.num,p.den,p.k,p.d,p.L,p.C,p.mark.lo,p.mark.hi,p.ell,p.budget,p.others]

private theorem signature_injective : Function.Injective signature := by
  rintro ⟨⟨a,b,c,d,e,f,⟨g,h⟩⟩,i,j,k⟩ ⟨⟨a',b',c',d',e',f',⟨g',h'⟩⟩,i',j',k'⟩ eq
  simpa [signature,and_assoc] using eq

theorem profile_eq {d : Interval} {raw : Option (OrdinaryRow d)} {p : TraceProfile}
    (h : raw.map (fun r => signature r.p) = some (signature p)) :
    raw.map (fun r => r.p) = some p := by
  cases raw with
  | none => simp at h
  | some r =>
    have eq : r.p=p := signature_injective (by simpa using h)
    simpa using eq

private theorem evidence {d : Interval} (raw : Option (OrdinaryRow d)) (p : TraceProfile)
    (h : raw.map (fun v => v.p) = some p) : OrdinaryEvidence p d := by
  cases e : raw with
  | none => simp [e] at h
  | some v =>
    have same : v.p = p := by simpa [e] using h
    exact same ▸ v.checked

private theorem row_eq {d : Interval} (raw : Option (OrdinaryRow d)) (p : TraceProfile)
    (h : raw.map (fun v => v.p) = some p) :
    raw = some ⟨p,evidence raw p h⟩ := by
  cases raw with
  | none => simp at h
  | some v =>
    cases v with
    | mk profile proof =>
      have same : profile = p := by simpa using h
      subst p
      rfl

/-- Every stored projection is checked once against the original physical table. -/
inductive Index {d : Interval} (get : ℕ → Option (OrdinaryRow d)) where
  | one (i : ℕ) (p : TraceProfile) (h : (get i).map (fun r => r.p) = some p)
  | join (mid : ℕ) (left right : Index get)

def Index.read {d : Interval} {get : ℕ → Option (OrdinaryRow d)} :
    Index get → ℕ → Option (OrdinaryRow d)
  | .one i p h, j => if i=j then some ⟨p,evidence (get i) p h⟩ else get j
  | .join k l r, j => if j<k then l.read j else r.read j

theorem Index.read_eq {d : Interval} {get : ℕ → Option (OrdinaryRow d)} (tree : Index get)
    (j : ℕ) : tree.read j = get j := by
  induction tree with
  | one i p h =>
    by_cases eq : i=j
    · subst j
      simpa [Index.read] using (row_eq (get i) p h).symm
    · simp [Index.read,eq]
  | join mid l r hl hr =>
    by_cases hj : j<mid <;> simp [Index.read,hj,hl,hr]

def table {n : ℕ} (source : OrdinaryTable n) (tree : Index source.getRow) : OrdinaryTable n :=
  {source with getRow := tree.read}

theorem table_eq {n : ℕ} (source : OrdinaryTable n) (tree : Index source.getRow) :
    table source tree = source := by
  have same : tree.read = source.getRow := funext tree.read_eq
  cases source
  simp [table,same]

end Borcea.LowDegreeCover.OrdinaryCache
