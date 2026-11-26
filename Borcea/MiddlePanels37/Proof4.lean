import Borcea.MiddlePanels37.Stage4
import Borcea.MiddlePanels37.SupportChecked

namespace Borcea.LowDegreeCover.MiddlePanels.Degree37.Stage4
open FiniteExclusions FiniteCells UniformBoxes FastCover
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private noncomputable def criterion := leaf 36 (71883/65536) (69887/65536) (236645/65536) ordinaryRows logRows witness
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
private theorem numeric : stage.numeric ordinaryRows logRows=true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨valid0,valid1⟩),(Bool.and_eq_true_iff.mpr ⟨valid2,valid3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨valid4,valid5⟩),(Bool.and_eq_true_iff.mpr ⟨valid6,valid7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨valid8,valid9⟩),(Bool.and_eq_true_iff.mpr ⟨valid10,valid11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨valid12,valid13⟩),(Bool.and_eq_true_iff.mpr ⟨valid14,valid15⟩)⟩)⟩)⟩)
private noncomputable def tile0 : Tree := centroidTree% "0 5 10 21 22 s a s a 5 11 6 a s 5 6 s a a"
private theorem cover0 : FastCover.check (fun j=>(boxes.get j).region) tile0 ⟨⟨0,17179869184⟩,⟨0,4294967296⟩,⟨0,2147483648⟩,⟨0,536870912⟩⟩=true := by decide +kernel
private noncomputable def tile1 : Tree := centroidTree% "12 0 12 46 0 76 s 48 r a 86 80 98 r s 48 r 87 80 99 r s 48 r a 88 89 a 81 100 r 81 101 r a s 48 r a s a s a"
private theorem cover1 : FastCover.check (fun j=>(boxes.get j).region) tile1 ⟨⟨0,4294967296⟩,⟨0,4294967296⟩,⟨2147483648,3221225472⟩,⟨0,536870912⟩⟩=true := by decide +kernel
private noncomputable def tile2 : Tree := centroidTree% "23"
private theorem cover2 : FastCover.check (fun j=>(boxes.get j).region) tile2 ⟨⟨0,2147483648⟩,⟨0,4294967296⟩,⟨3221225472,3758096384⟩,⟨0,536870912⟩⟩=true := by decide +kernel
private noncomputable def tile3 : Tree := centroidTree% "29"
private theorem cover3 : FastCover.check (fun j=>(boxes.get j).region) tile3 ⟨⟨0,1073741824⟩,⟨0,4294967296⟩,⟨3758096384,4294967296⟩,⟨0,536870912⟩⟩=true := by decide +kernel
private noncomputable def tile4 : Tree := centroidTree% "47 102 103 a 104 103 a s 102 123 124 a 123 125 a s a 47 102 156 59 r s a 157 59 r 157 59 r s 158 59 r 158 59 r s a a s r 59 r a"
private theorem cover4 : FastCover.check (fun j=>(boxes.get j).region) tile4 ⟨⟨1073741824,2147483648⟩,⟨0,4294967296⟩,⟨3758096384,4026531840⟩,⟨0,536870912⟩⟩=true := by decide +kernel
private noncomputable def tile5 : Tree := centroidTree% "77 29 29 104 159 60 r 159 60 r s r a a s 60 r"
private theorem cover5 : FastCover.check (fun j=>(boxes.get j).region) tile5 ⟨⟨1073741824,1610612736⟩,⟨0,4294967296⟩,⟨4026531840,4294967296⟩,⟨0,536870912⟩⟩=true := by decide +kernel
private noncomputable def tile6 : Tree := centroidTree% "104 103 a 90 s 126 160 61 r s 156 61 r 156 61 r s a 157 61 r 157 61 r s 158 61 r 158 61 r s a a 160 61 r 160 61 r s 156 61 r 156 61 r s a 157 61 r 161 61 r s 158 61 r 162 61 r s a a s r 61 r"
private theorem cover6 : FastCover.check (fun j=>(boxes.get j).region) tile6 ⟨⟨1610612736,2147483648⟩,⟨0,4294967296⟩,⟨4026531840,4294967296⟩,⟨0,536870912⟩⟩=true := by decide +kernel
private noncomputable def tile7 : Tree := centroidTree% "78 91 92 a s 49 r 78 79 114 127 128 a s r s 79 115 129 130 a s r 79 129 130 a 129 130 a s r s a 49 r a"
private theorem cover7 : FastCover.check (fun j=>(boxes.get j).region) tile7 ⟨⟨2147483648,3221225472⟩,⟨0,4294967296⟩,⟨3221225472,3489660928⟩,⟨0,536870912⟩⟩=true := by decide +kernel
private noncomputable def tile8 : Tree := centroidTree% "82 105 r 82 131 132 a 131 132 a s r s 93 106 82 106 133 s r s a a 49 r 79 127 128 a 127 128 a s 129 134 s 135 163 164 r s a a 136 165 166 r s 167 168 r 167 168 r s a 169 170 r 169 170 r s 163 164 r 163 164 r s a a s r 49 r a"
private theorem cover8 : FastCover.check (fun j=>(boxes.get j).region) tile8 ⟨⟨2147483648,3221225472⟩,⟨0,4294967296⟩,⟨3489660928,3758096384⟩,⟨0,536870912⟩⟩=true := by decide +kernel
private noncomputable def tile9 : Tree := centroidTree% "80 137 138 a 137 138 a s 116 139 140 a s a 137 138 a 137 141 a s 139 142 a 171 172 r 173 174 r a s a s r 48 r 81 100 117 s 143 144 a 175 176 r 145 a s s 107 118 146 147 a s s a r 48 r a"
private theorem cover9 : FastCover.check (fun j=>(boxes.get j).region) tile9 ⟨⟨3221225472,4294967296⟩,⟨0,4294967296⟩,⟨3221225472,3489660928⟩,⟨0,536870912⟩⟩=true := by decide +kernel
private noncomputable def tile10 : Tree := centroidTree% "80 177 178 r 171 179 r a 177 178 r 171 179 r a s 177 178 r 171 179 r a 177 178 r 171 179 r a s s 171 172 r 173 174 r a 171 172 r 173 174 r a s 171 172 r 173 174 r a 171 172 r 148 a s s a r"
private theorem cover10 : FastCover.check (fun j=>(boxes.get j).region) tile10 ⟨⟨3221225472,3758096384⟩,⟨0,2147483648⟩,⟨3489660928,3758096384⟩,⟨0,536870912⟩⟩=true := by decide +kernel
private noncomputable def tile11 : Tree := centroidTree% "81 175 176 r 180 181 r a 175 176 r 149 a s 150 147 a 108 s a 151 149 a 119 s 108 a s r"
private theorem cover11 : FastCover.check (fun j=>(boxes.get j).region) tile11 ⟨⟨3758096384,4294967296⟩,⟨0,2147483648⟩,⟨3489660928,3758096384⟩,⟨0,536870912⟩⟩=true := by decide +kernel
private noncomputable def tile12 : Tree := centroidTree% "48"
private theorem cover12 : FastCover.check (fun j=>(boxes.get j).region) tile12 ⟨⟨3221225472,4294967296⟩,⟨2147483648,4294967296⟩,⟨3489660928,3758096384⟩,⟨0,536870912⟩⟩=true := by decide +kernel
private noncomputable def tile13 : Tree := centroidTree% "82 131 182 183 r s 132 184 185 r s a 186 187 r 186 187 r s 188 189 r 188 189 r s a a 182 183 r 182 183 r s 184 185 r 184 185 r s a 186 187 r 186 187 r s 188 189 r 188 189 r s a a s r 49 r"
private theorem cover13 : FastCover.check (fun j=>(boxes.get j).region) tile13 ⟨⟨2147483648,2684354560⟩,⟨0,4294967296⟩,⟨3758096384,4026531840⟩,⟨0,536870912⟩⟩=true := by decide +kernel
private noncomputable def tile14 : Tree := centroidTree% "79 165 166 r 165 166 r s 167 168 r 167 168 r s a 169 170 r 163 164 r a 169 170 r 163 164 r a s a 165 166 r 167 168 r a 165 166 r 167 168 r a s 169 170 r 163 164 r a 169 170 r 163 164 r a s a s r 49 r"
private theorem cover14 : FastCover.check (fun j=>(boxes.get j).region) tile14 ⟨⟨2684354560,3221225472⟩,⟨0,4294967296⟩,⟨3758096384,4026531840⟩,⟨0,536870912⟩⟩=true := by decide +kernel
private noncomputable def tile15 : Tree := centroidTree% "82 182 183 r 182 183 r s 184 185 r 184 185 r s a 186 187 r 188 189 r a 186 187 r 188 189 r a s a 182 183 r 184 185 r a 182 183 r 184 185 r a s 186 187 r 188 189 r a 186 187 r 120 a s a s r"
private theorem cover15 : FastCover.check (fun j=>(boxes.get j).region) tile15 ⟨⟨2147483648,2684354560⟩,⟨0,2147483648⟩,⟨4026531840,4294967296⟩,⟨0,536870912⟩⟩=true := by decide +kernel
private noncomputable def tile16 : Tree := centroidTree% "79 165 166 r 167 168 r a 165 166 r 167 168 r a s 169 170 r 152 a 109 s a 153 154 a 120 s 109 a s r"
private theorem cover16 : FastCover.check (fun j=>(boxes.get j).region) tile16 ⟨⟨2684354560,3221225472⟩,⟨0,2147483648⟩,⟨4026531840,4294967296⟩,⟨0,536870912⟩⟩=true := by decide +kernel
private noncomputable def tile17 : Tree := centroidTree% "49"
private theorem cover17 : FastCover.check (fun j=>(boxes.get j).region) tile17 ⟨⟨2147483648,3221225472⟩,⟨2147483648,4294967296⟩,⟨4026531840,4294967296⟩,⟨0,536870912⟩⟩=true := by decide +kernel
private noncomputable def tile18 : Tree := centroidTree% "80 177 178 r 171 179 r a 177 178 r 171 179 r a s 155 148 a 121 s a 177 178 r 110 a 122 s 110 a s r 48 r 62 48 r s 63 48 r 63 48 r s a"
private theorem cover18 : FastCover.check (fun j=>(boxes.get j).region) tile18 ⟨⟨3221225472,4294967296⟩,⟨0,4294967296⟩,⟨3758096384,4294967296⟩,⟨0,536870912⟩⟩=true := by decide +kernel
private noncomputable def tile19 : Tree := centroidTree% "10 36 s 30 a 50 51 a 83 85 111 r 94 a s 39 r 51 84 s 39 r a s 37 38 s a s 24 31 32 a s a"
private theorem cover19 : FastCover.check (fun j=>(boxes.get j).region) tile19 ⟨⟨4294967296,8589934592⟩,⟨0,4294967296⟩,⟨2147483648,3221225472⟩,⟨0,536870912⟩⟩=true := by decide +kernel
private noncomputable def tile20 : Tree := centroidTree% "85 95 112 113 a s r 96 97 a 65 s a 64 65 a s 39 r 66 67 r 66 67 r s 68 69 r 68 69 r s a a 64 39 r 65 39 r a 64 39 r 65 39 r a s 66 67 r 68 69 r a 66 67 r 68 69 r a s a s"
private theorem cover20 : FastCover.check (fun j=>(boxes.get j).region) tile20 ⟨⟨4294967296,6442450944⟩,⟨0,4294967296⟩,⟨3221225472,4294967296⟩,⟨0,536870912⟩⟩=true := by decide +kernel
private noncomputable def tile21 : Tree := centroidTree% "70 71 r 72 73 r a 70 71 r 72 73 r a s 70 71 r 72 73 r a 40 s s 52 53 a 74 75 r 54 a s 33 s a"
private theorem cover21 : FastCover.check (fun j=>(boxes.get j).region) tile21 ⟨⟨6442450944,8589934592⟩,⟨0,4294967296⟩,⟨3221225472,4294967296⟩,⟨0,536870912⟩⟩=true := by decide +kernel
private noncomputable def tile22 : Tree := centroidTree% "25 26 s 13 a 55 56 a 41 s 57 58 a 42 s a 27 s 34 35 a 28 s a s 14 15 a 16 17 a s a"
private theorem cover22 : FastCover.check (fun j=>(boxes.get j).region) tile22 ⟨⟨8589934592,17179869184⟩,⟨0,4294967296⟩,⟨2147483648,4294967296⟩,⟨0,536870912⟩⟩=true := by decide +kernel
private noncomputable def tile23 : Tree := centroidTree% "20 1 s 20 1 s a 20 1 s 20 1 s a a 1 s 7 8 s 18 19 a 9 s a s 20 20 43 44 s 43 45 s a a a 2 s 2 s 3 4 a s a"
private theorem cover23 : FastCover.check (fun j=>(boxes.get j).region) tile23 ⟨⟨17179869184,34359738368⟩,⟨0,4294967296⟩,⟨0,4294967296⟩,⟨0,536870912⟩⟩=true := by decide +kernel
private theorem geometry : stage.geometry=true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨cover0,(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨cover1,(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨cover2,(Bool.and_eq_true_iff.mpr ⟨cover3,(Bool.and_eq_true_iff.mpr ⟨cover4,(Bool.and_eq_true_iff.mpr ⟨cover5,cover6⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨cover7,cover8⟩),(Bool.and_eq_true_iff.mpr ⟨cover9,(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨cover10,cover11⟩),cover12⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨cover13,cover14⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨cover15,cover16⟩),cover17⟩)⟩),cover18⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨cover19,(Bool.and_eq_true_iff.mpr ⟨cover20,cover21⟩)⟩)⟩),cover22⟩)⟩),cover23⟩)
theorem verified : SlabExcludes 36 U₀ (4096/65536) (8192/65536) :=
  stage.excludes U₀ ordinaryRows logRows (by decide +kernel) geometry numeric

end Borcea.LowDegreeCover.MiddlePanels.Degree37.Stage4
