import Borcea.MiddlePanels37.Stage5
import Borcea.MiddlePanels37.SupportChecked

namespace Borcea.LowDegreeCover.MiddlePanels.Degree37.Stage5
open FiniteExclusions FiniteCells UniformBoxes FastCover
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private noncomputable def criterion := leaf 36 (74021/65536) (71965/65536) (236645/65536) ordinaryRows logRows witness
private theorem valid0 : bank0.test criterion=true := by decide +kernel
private theorem valid1 : bank1.test criterion=true := by decide +kernel
private theorem valid2 : bank2.test criterion=true := by decide +kernel
private theorem valid3 : bank3.test criterion=true := by decide +kernel
private theorem valid4 : bank4.test criterion=true := by decide +kernel
private theorem valid5 : bank5.test criterion=true := by decide +kernel
private theorem valid6 : bank6.test criterion=true := by decide +kernel
private theorem valid7 : bank7.test criterion=true := by decide +kernel
private theorem valid8 : bank8.test criterion=true := by decide +kernel
private theorem valid9 : bank9.test criterion=true := by decide +kernel
private theorem valid10 : bank10.test criterion=true := by decide +kernel
private theorem valid11 : bank11.test criterion=true := by decide +kernel
private theorem valid12 : bank12.test criterion=true := by decide +kernel
private theorem valid13 : bank13.test criterion=true := by decide +kernel
private theorem valid14 : bank14.test criterion=true := by decide +kernel
private theorem valid15 : bank15.test criterion=true := by decide +kernel
private theorem valid16 : bank16.test criterion=true := by decide +kernel
private theorem numeric : stage.numeric ordinaryRows logRows=true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨valid0,valid1⟩),(Bool.and_eq_true_iff.mpr ⟨valid2,valid3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨valid4,valid5⟩),(Bool.and_eq_true_iff.mpr ⟨valid6,valid7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨valid8,valid9⟩),(Bool.and_eq_true_iff.mpr ⟨valid10,valid11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨valid12,valid13⟩),(Bool.and_eq_true_iff.mpr ⟨valid14,(Bool.and_eq_true_iff.mpr ⟨valid15,valid16⟩)⟩)⟩)⟩)⟩)
private noncomputable def tile0 : Tree := centroidTree% "0 5 0 20 21 s a s a 5 9 10 a s 5 6 s a a"
private theorem cover0 : FastCover.check (fun j=>(boxes.get j).region) tile0 ⟨⟨0,17179869184⟩,⟨0,4294967296⟩,⟨0,2147483648⟩,⟨0,268435456⟩⟩=true := by decide +kernel
private noncomputable def tile1 : Tree := centroidTree% "11 22 30 46 81 90 91 a s 49 r a 92 84 119 120 s r s 84 102 r 84 102 121 s r s a 49 r 85 103 r 85 104 r s 85 105 r 85 105 r s a 49 r a s a s a"
private theorem cover1 : FastCover.check (fun j=>(boxes.get j).region) tile1 ⟨⟨0,4294967296⟩,⟨0,4294967296⟩,⟨2147483648,3221225472⟩,⟨0,268435456⟩⟩=true := by decide +kernel
private noncomputable def tile2 : Tree := centroidTree% "23"
private theorem cover2 : FastCover.check (fun j=>(boxes.get j).region) tile2 ⟨⟨0,1073741824⟩,⟨0,4294967296⟩,⟨3221225472,4294967296⟩,⟨0,268435456⟩⟩=true := by decide +kernel
private noncomputable def tile3 : Tree := centroidTree% "11 47 47 11 106 11 47 132 a s r s 60 r a a s"
private theorem cover3 : FastCover.check (fun j=>(boxes.get j).region) tile3 ⟨⟨1073741824,2147483648⟩,⟨0,4294967296⟩,⟨3221225472,3758096384⟩,⟨0,268435456⟩⟩=true := by decide +kernel
private noncomputable def tile4 : Tree := centroidTree% "48 107 106 a 108 106 a s 107 122 132 159 59 r s a a 48 107 160 59 r s a 161 59 r 161 59 r s 159 59 r 159 59 r s a a s r 59 r a"
private theorem cover4 : FastCover.check (fun j=>(boxes.get j).region) tile4 ⟨⟨1073741824,2147483648⟩,⟨0,4294967296⟩,⟨3758096384,4026531840⟩,⟨0,268435456⟩⟩=true := by decide +kernel
private noncomputable def tile5 : Tree := centroidTree% "82 23 23 108 162 163 r 162 164 r s r a a s 60 r"
private theorem cover5 : FastCover.check (fun j=>(boxes.get j).region) tile5 ⟨⟨1073741824,1610612736⟩,⟨0,4294967296⟩,⟨4026531840,4294967296⟩,⟨0,268435456⟩⟩=true := by decide +kernel
private noncomputable def tile6 : Tree := centroidTree% "108 106 a 93 s 133 165 166 r s 160 167 r 160 166 r s a 161 167 r 161 166 r s 159 168 r 159 168 r s a a 165 163 r 165 164 r s 160 163 r 160 164 r s a 161 163 r 201 202 s 164 r s 169 168 r 170 168 r s a a s r 60 r"
private theorem cover6 : FastCover.check (fun j=>(boxes.get j).region) tile6 ⟨⟨1610612736,2147483648⟩,⟨0,4294967296⟩,⟨4026531840,4294967296⟩,⟨0,268435456⟩⟩=true := by decide +kernel
private noncomputable def tile7 : Tree := centroidTree% "61 94 86 94 61 110 a s r s 50 r a 83 109 r 83 134 135 a 134 135 a s r s 83 123 136 137 a s r 83 136 137 a 136 137 a s r s a 50 r a"
private theorem cover7 : FastCover.check (fun j=>(boxes.get j).region) tile7 ⟨⟨2147483648,3221225472⟩,⟨0,4294967296⟩,⟨3221225472,3489660928⟩,⟨0,268435456⟩⟩=true := by decide +kernel
private noncomputable def tile8 : Tree := centroidTree% "86 124 138 139 a s r 86 138 139 a 138 139 a s r s 95 110 86 140 171 172 r s r s a a 50 r"
private theorem cover8 : FastCover.check (fun j=>(boxes.get j).region) tile8 ⟨⟨2147483648,2684354560⟩,⟨0,4294967296⟩,⟨3489660928,3758096384⟩,⟨0,268435456⟩⟩=true := by decide +kernel
private noncomputable def tile9 : Tree := centroidTree% "83 134 135 a 134 135 a s 136 173 174 r s 141 175 176 r s a a 142 177 178 r s 179 180 r 179 180 r s a 173 174 r 173 174 r s 175 176 r 175 176 r s a a s r 50 r"
private theorem cover9 : FastCover.check (fun j=>(boxes.get j).region) tile9 ⟨⟨2684354560,3221225472⟩,⟨0,4294967296⟩,⟨3489660928,3758096384⟩,⟨0,268435456⟩⟩=true := by decide +kernel
private noncomputable def tile10 : Tree := centroidTree% "84 143 144 a 125 144 a s 145 146 a 145 146 a s a 125 144 181 182 r s a 147 183 184 r a 183 185 r 183 184 r a s a s r 49 r 85 126 148 149 a s 186 187 r 150 a 186 187 r 188 189 r a s s 111 127 190 191 r 151 a s s a r 49 r a"
private theorem cover10 : FastCover.check (fun j=>(boxes.get j).region) tile10 ⟨⟨3221225472,4294967296⟩,⟨0,4294967296⟩,⟨3221225472,3489660928⟩,⟨0,268435456⟩⟩=true := by decide +kernel
private noncomputable def tile11 : Tree := centroidTree% "84 192 193 r 192 193 r s 181 182 r 181 182 r s a 183 185 r 183 184 r a 183 185 r 183 184 r a s a 192 193 r 181 182 r a 192 193 r 181 182 r a s 183 185 r 183 184 r a 183 185 r 183 184 r a s a s r"
private theorem cover11 : FastCover.check (fun j=>(boxes.get j).region) tile11 ⟨⟨3221225472,3758096384⟩,⟨0,2147483648⟩,⟨3489660928,3758096384⟩,⟨0,268435456⟩⟩=true := by decide +kernel
private noncomputable def tile12 : Tree := centroidTree% "85 186 187 r 188 189 r a 186 187 r 188 189 r a s 190 191 r 152 a 112 s a 186 187 r 153 a 128 s 112 a s r"
private theorem cover12 : FastCover.check (fun j=>(boxes.get j).region) tile12 ⟨⟨3758096384,4294967296⟩,⟨0,2147483648⟩,⟨3489660928,3758096384⟩,⟨0,268435456⟩⟩=true := by decide +kernel
private noncomputable def tile13 : Tree := centroidTree% "49"
private theorem cover13 : FastCover.check (fun j=>(boxes.get j).region) tile13 ⟨⟨3221225472,4294967296⟩,⟨2147483648,4294967296⟩,⟨3489660928,3758096384⟩,⟨0,268435456⟩⟩=true := by decide +kernel
private noncomputable def tile14 : Tree := centroidTree% "86 138 194 195 r s 196 197 r 196 197 r s a 198 199 r 198 199 r s 171 172 r 171 172 r s a a 194 195 r 194 195 r s 196 197 r 196 197 r s a 198 199 r 198 199 r s 171 172 r 171 172 r s a a s r 50 r"
private theorem cover14 : FastCover.check (fun j=>(boxes.get j).region) tile14 ⟨⟨2147483648,2684354560⟩,⟨0,4294967296⟩,⟨3758096384,4026531840⟩,⟨0,268435456⟩⟩=true := by decide +kernel
private noncomputable def tile15 : Tree := centroidTree% "83 177 178 r 177 178 r s 179 180 r 179 180 r s a 173 174 r 175 176 r a 173 174 r 175 176 r a s a 177 178 r 179 180 r a 177 178 r 179 180 r a s 173 174 r 175 176 r a 173 174 r 175 176 r a s a s r 50 r"
private theorem cover15 : FastCover.check (fun j=>(boxes.get j).region) tile15 ⟨⟨2684354560,3221225472⟩,⟨0,4294967296⟩,⟨3758096384,4026531840⟩,⟨0,268435456⟩⟩=true := by decide +kernel
private noncomputable def tile16 : Tree := centroidTree% "86 194 195 r 194 195 r s 196 197 r 196 197 r s a 198 199 r 171 172 r a 198 199 r 171 172 r a s a 200 195 r 196 197 r a 200 195 r 196 197 r a s 198 199 r 171 172 r a 198 199 r 154 a s a s r"
private theorem cover16 : FastCover.check (fun j=>(boxes.get j).region) tile16 ⟨⟨2147483648,2684354560⟩,⟨0,2147483648⟩,⟨4026531840,4294967296⟩,⟨0,268435456⟩⟩=true := by decide +kernel
private noncomputable def tile17 : Tree := centroidTree% "83 177 178 r 179 180 r a 177 178 r 179 180 r a s 173 174 r 155 a 113 s a 177 178 r 156 a 129 s 113 a s r"
private theorem cover17 : FastCover.check (fun j=>(boxes.get j).region) tile17 ⟨⟨2684354560,3221225472⟩,⟨0,2147483648⟩,⟨4026531840,4294967296⟩,⟨0,268435456⟩⟩=true := by decide +kernel
private noncomputable def tile18 : Tree := centroidTree% "50"
private theorem cover18 : FastCover.check (fun j=>(boxes.get j).region) tile18 ⟨⟨2147483648,3221225472⟩,⟨2147483648,4294967296⟩,⟨4026531840,4294967296⟩,⟨0,268435456⟩⟩=true := by decide +kernel
private noncomputable def tile19 : Tree := centroidTree% "84 192 193 r 181 182 r a 192 193 r 181 182 r a s 183 185 r 157 a 114 s a 192 193 r 158 a 130 s 114 a s r 49 r 62 49 r s 63 49 r 63 49 r s a"
private theorem cover19 : FastCover.check (fun j=>(boxes.get j).region) tile19 ⟨⟨3221225472,4294967296⟩,⟨0,4294967296⟩,⟨3758096384,4294967296⟩,⟨0,268435456⟩⟩=true := by decide +kernel
private noncomputable def tile20 : Tree := centroidTree% "37 22 51 a s 31 a 87 96 97 a s 39 r 52 a 98 97 a 64 115 r 64 116 r a s 88 99 100 a s a 39 r s 38 53 54 a s a s 24 32 33 a s a"
private theorem cover20 : FastCover.check (fun j=>(boxes.get j).region) tile20 ⟨⟨4294967296,8589934592⟩,⟨0,4294967296⟩,⟨2147483648,3221225472⟩,⟨0,268435456⟩⟩=true := by decide +kernel
private noncomputable def tile21 : Tree := centroidTree% "64 115 116 a 131 118 s 117 a s 118 65 a 70 s s r 101 100 a 89 s 65 s a 39 r 66 67 r 66 67 r s 68 69 r 68 69 r s a a 70 39 r 65 39 r a 70 39 r 65 39 r a s 66 67 r 68 69 r a 66 67 r 68 69 r a s a s"
private theorem cover21 : FastCover.check (fun j=>(boxes.get j).region) tile21 ⟨⟨4294967296,6442450944⟩,⟨0,4294967296⟩,⟨3221225472,4294967296⟩,⟨0,268435456⟩⟩=true := by decide +kernel
private noncomputable def tile22 : Tree := centroidTree% "71 72 r 73 74 r a 71 72 r 73 74 r a s 71 72 r 73 74 r a 40 s s 75 76 r 55 a 75 76 r 77 78 r a s 34 s a"
private theorem cover22 : FastCover.check (fun j=>(boxes.get j).region) tile22 ⟨⟨6442450944,8589934592⟩,⟨0,4294967296⟩,⟨3221225472,4294967296⟩,⟨0,268435456⟩⟩=true := by decide +kernel
private noncomputable def tile23 : Tree := centroidTree% "25 26 s 10 27 s a 56 79 80 r a 41 s 57 58 a 42 s a 28 s 35 36 a 29 s a s 12 13 s 6 14 s 14 s a a"
private theorem cover23 : FastCover.check (fun j=>(boxes.get j).region) tile23 ⟨⟨8589934592,17179869184⟩,⟨0,4294967296⟩,⟨2147483648,4294967296⟩,⟨0,268435456⟩⟩=true := by decide +kernel
private noncomputable def tile24 : Tree := centroidTree% "19 1 s 19 1 s a 19 1 s 19 1 s a a 1 s 15 16 a 7 s 17 18 a 8 s a s 19 19 43 44 s 43 45 s a a a 2 s 2 s 3 4 a s a"
private theorem cover24 : FastCover.check (fun j=>(boxes.get j).region) tile24 ⟨⟨17179869184,34359738368⟩,⟨0,4294967296⟩,⟨0,4294967296⟩,⟨0,268435456⟩⟩=true := by decide +kernel
private theorem geometry : stage.geometry=true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨cover0,(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨cover1,(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨cover2,(Bool.and_eq_true_iff.mpr ⟨cover3,(Bool.and_eq_true_iff.mpr ⟨cover4,(Bool.and_eq_true_iff.mpr ⟨cover5,cover6⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨cover7,(Bool.and_eq_true_iff.mpr ⟨cover8,cover9⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨cover10,(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨cover11,cover12⟩),cover13⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨cover14,cover15⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨cover16,cover17⟩),cover18⟩)⟩),cover19⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨cover20,(Bool.and_eq_true_iff.mpr ⟨cover21,cover22⟩)⟩)⟩),cover23⟩)⟩),cover24⟩)
theorem verified : SlabExcludes 36 U₀ (2048/65536) (4096/65536) :=
  stage.excludes U₀ ordinaryRows logRows (by decide +kernel) geometry numeric

end Borcea.LowDegreeCover.MiddlePanels.Degree37.Stage5
