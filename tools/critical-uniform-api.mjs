import fs from "node:fs";

// The coefficients are separated from the tree proofs so numerical box
// checkers can import their short rational register independently.
const [input, coeffFile, transferFile, gridStartText="32", gridCountText="160", space="Uniform",
  gridDenText="128", idStartText] = process.argv.slice(2);
const gridStart=Number(gridStartText), gridCount=Number(gridCountText), gridDen=Number(gridDenText);
const idStart=idStartText===undefined?2*gridStart:Number(idStartText);
const entries = fs.readFileSync(input,"utf8").trim().split(/\r?\n/).map(line => line.split(","));
const coeff = ["import Borcea.CriticalRayCertificate", "",
  "namespace Borcea.FiniteExclusions.CriticalRayCertificate.Uniform", "",
  "private structure Plane where",
  "  C : ℚ", "  c₁ : ℚ", "  c₂ : ℚ", "  L : ℚ", "",
  "private def planes : Array Plane := #["];
const transfer = ["import Borcea.CriticalRayUniform", "import Borcea.CriticalRayUniformCoeffs",
  "import Borcea.CriticalRayPureMoment", "",
  "namespace Borcea.FiniteExclusions.CriticalRayCertificate.Uniform", "open BorceaVariance", "",
  "private def proofs : Array {w : Witness // w.valid=true} := #["];
for (let i=0; i<entries.length; i++) {
  const [id,kind,left,right,C,c1,c2,L,h] = entries[i];
  if (+id !== i+idStart || kind!=="D" || +h!==0 || +left!==64*(gridStart+Math.floor(i/2))/gridDen ||
      +right!==64*(gridStart+1+Math.floor(i/2))/gridDen) throw Error("Unexpected interval or exponent in row "+id);
  const suffix = i === entries.length-1 ? "]" : ",";
  coeff.push("  ⟨"+[C,c1,c2,L].join(", ")+"⟩"+suffix);
  transfer.push("  ⟨row"+id+", valid"+id+"⟩"+suffix);
}
if (entries.length!==2*gridCount) throw Error("Incomplete uniform grid");
coeff.push("", "def coeff (j : Fin 160) (side : Fin 2) : Row :=",
  "  let p := planes[2*j.val+side.val]'(by",
  "    have hs : planes.size=320 := by decide +kernel",
  "    omega)",
  "  ⟨(32+(j.val:ℚ))/128,(33+(j.val:ℚ))/128,41,25,p.C,p.c₁,p.c₂,p.L,0⟩", "",
  "end Borcea.FiniteExclusions.CriticalRayCertificate.Uniform", "");
transfer.push("", "private def proofAt (j : Fin 160) (side : Fin 2) : {w : Witness // w.valid=true} :=",
  "  proofs[2*j.val+side.val]'(by",
  "    have hs : proofs.size=320 := by decide +kernel",
  "    omega)", "",
  "set_option maxHeartbeats 0 in", "set_option maxRecDepth 16000 in",
  "private theorem exact_coeff : ∀ j side, (proofAt j side).val.row=coeff j side := by decide +kernel", "",
  "theorem physical_floor1710_of_budget {m : ℕ} (hm : 0<m) (hM : m≤299)",
  "    (a : ℝ) (ha : 0≤a) (ha₄ : a≤4) (z : Fin (m+1) → ℂ) (c : ℂ)",
  "    (hz : ∑ j,z j=0) (hcost : ∑ j,‖z j-c‖^(17/10:ℝ) ≤ (m+1:ℕ))",
  "    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)",
  "    (hfar : ∀ j,1≤‖(a:ℂ)-ζ j‖) (j : Fin 160) (side : Fin 2)",
  "    (haA : (32+(j.val:ℝ))/128≤a) (haB : a≤(33+(j.val:ℝ))/128)",
  "    {T : ℝ} (hT : criticalBudget1710 true m ((∑ k,‖z k‖^2)/((m:ℝ)+1)) ≤ T) :",
  "    let p := coeff j side",
  "    (p.C:ℝ)+p.c₁*a+p.c₂*secondMoment (reciprocalFamily a ζ)-p.L*T ≤",
  "      (mean (reciprocalFamily a ζ)).re := by",
  "  let p := coeff j side",
  "  let w := (proofAt j side).val",
  "  have hw : w.valid=true := (proofAt j side).property",
  "  have he : w.row=p := exact_coeff j side",
  "  have ht : (exponent w.row:ℝ)=criticalExponent1710 true := by rw [he]; norm_num [p,coeff,exponent,criticalExponent1710]",
  "  have hA : (w.row.A:ℝ)≤a := by rw [he]; simpa [p,coeff] using haA",
  "  have hB : a≤(w.row.B:ℝ) := by rw [he]; simpa [p,coeff] using haB",
  "  have hh : w.row.h=0 := by rw [he]; rfl",
  "  have h := w.secondary_floor_of_budget hw hm hM ht hh a ha ha₄ z c hz hcost ζ hζ hfar hA hB hT",
  "  rw [he] at h",
  "  exact h", "");
const begin=transfer.findIndex(l=>l.startsWith("theorem physical_floor1710_of_budget"));
const body=transfer.findIndex((l,i)=>i>begin&&l.includes(".re := by"));
const easy=transfer.slice(begin,body+1).filter(l=>!l.startsWith("    {T : ℝ}")).map(l=>
  l.replace("physical_floor1710_of_budget","physical_floor1710")
   .replace("p.L*T","p.L*(101/100)").replace("128)","128) :"));
transfer.push(...easy,
  "  apply physical_floor1710_of_budget hm hM a ha ha₄ z c hz hcost ζ hζ hfar j side haA haB",
  "  dsimp only [criticalBudget1710,ite_true]",
  "  apply sub_le_self", "  positivity", "",
  "end Borcea.FiniteExclusions.CriticalRayCertificate.Uniform", "");
const rename = l => l.replaceAll("Uniform",space).replaceAll("Fin 160","Fin "+gridCount)
  .replaceAll(".size=320",".size="+2*gridCount).replaceAll("(32+","("+gridStart+"+")
  .replaceAll("(33+","("+(gridStart+1)+"+").replaceAll("/128","/"+gridDen);
fs.writeFileSync(coeffFile, coeff.map(rename).join("\n"));
fs.writeFileSync(transferFile, transfer.map(rename).join("\n"));
