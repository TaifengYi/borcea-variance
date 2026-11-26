import Borcea.MiddlePanels37.Stage3
import Borcea.MiddlePanels37.SupportChecked

namespace Borcea.LowDegreeCover.MiddlePanels.Degree37.Stage3
open FiniteExclusions FiniteCells UniformBoxes FastCover
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private noncomputable def criterion := leaf 36 (69920/65536) (67978/65536) (236645/65536) ordinaryRows logRows witness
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
private noncomputable def tile0 : Tree := centroidTree% "0 5 12 20 21 s a s a 5 13 6 a s 5 6 s a a"
private theorem cover0 : FastCover.check (fun j=>(boxes.get j).region) tile0 ⟨⟨0,17179869184⟩,⟨0,4294967296⟩,⟨0,2147483648⟩,⟨0,1073741824⟩⟩=true := by decide +kernel
private noncomputable def tile1 : Tree := centroidTree% "14 0 26 0 54 55 a 83 84 a 60 r 85 86 a 62 r a s s a s a"
private theorem cover1 : FastCover.check (fun j=>(boxes.get j).region) tile1 ⟨⟨0,4294967296⟩,⟨0,4294967296⟩,⟨2147483648,3221225472⟩,⟨0,1073741824⟩⟩=true := by decide +kernel
private noncomputable def tile2 : Tree := centroidTree% "14"
private theorem cover2 : FastCover.check (fun j=>(boxes.get j).region) tile2 ⟨⟨0,2147483648⟩,⟨0,4294967296⟩,⟨3221225472,3758096384⟩,⟨0,1073741824⟩⟩=true := by decide +kernel
private noncomputable def tile3 : Tree := centroidTree% "27"
private theorem cover3 : FastCover.check (fun j=>(boxes.get j).region) tile3 ⟨⟨0,1073741824⟩,⟨0,4294967296⟩,⟨3758096384,4294967296⟩,⟨0,1073741824⟩⟩=true := by decide +kernel
private noncomputable def tile4 : Tree := centroidTree% "44 77 78 14 118 119 a s r 78 118 119 a 118 120 a s r s a 56 r a"
private theorem cover4 : FastCover.check (fun j=>(boxes.get j).region) tile4 ⟨⟨1073741824,2147483648⟩,⟨0,4294967296⟩,⟨3758096384,4026531840⟩,⟨0,1073741824⟩⟩=true := by decide +kernel
private noncomputable def tile5 : Tree := centroidTree% "44 27 27 106 44 106 148 r s r a a s 56 r"
private theorem cover5 : FastCover.check (fun j=>(boxes.get j).region) tile5 ⟨⟨1073741824,1610612736⟩,⟨0,4294967296⟩,⟨4026531840,4294967296⟩,⟨0,1073741824⟩⟩=true := by decide +kernel
private noncomputable def tile6 : Tree := centroidTree% "78 121 149 150 r s 122 151 152 r s a 153 154 r 153 154 r s 155 156 r 155 156 r s a a 149 150 r 157 148 r s 151 152 r 158 148 r s a 153 154 r 185 186 s 154 r s 155 156 r 159 156 r s a a s r 56 r"
private theorem cover6 : FastCover.check (fun j=>(boxes.get j).region) tile6 ⟨⟨1610612736,2147483648⟩,⟨0,4294967296⟩,⟨4026531840,4294967296⟩,⟨0,1073741824⟩⟩=true := by decide +kernel
private noncomputable def tile7 : Tree := centroidTree% "45 87 79 87 123 124 a s r s 34 r 79 92 r 79 125 126 a 108 126 a s r s 34 r a a"
private theorem cover7 : FastCover.check (fun j=>(boxes.get j).region) tile7 ⟨⟨2147483648,3221225472⟩,⟨0,4294967296⟩,⟨3221225472,3489660928⟩,⟨0,1073741824⟩⟩=true := by decide +kernel
private noncomputable def tile8 : Tree := centroidTree% "88 80 88 127 128 a s r s 80 107 129 130 a s r 80 129 130 a 129 130 a s r s a 46 r 79 123 124 a 123 124 a s 108 126 160 161 r s a a 123 162 163 r s 131 164 165 r s a 166 167 r 160 161 r a 166 167 r 160 161 r a s a s r 34 r a"
private theorem cover8 : FastCover.check (fun j=>(boxes.get j).region) tile8 ⟨⟨2147483648,3221225472⟩,⟨0,4294967296⟩,⟨3489660928,3758096384⟩,⟨0,1073741824⟩⟩=true := by decide +kernel
private noncomputable def tile9 : Tree := centroidTree% "80 127 128 a 127 128 a s 132 168 169 r s 170 171 r 170 171 r s a a 133 172 173 r s 174 175 r 174 175 r s a 168 169 r 168 169 r s 170 171 r 170 171 r s a a s r 46 r"
private theorem cover9 : FastCover.check (fun j=>(boxes.get j).region) tile9 ⟨⟨2147483648,2684354560⟩,⟨0,4294967296⟩,⟨3758096384,4026531840⟩,⟨0,1073741824⟩⟩=true := by decide +kernel
private noncomputable def tile10 : Tree := centroidTree% "79 162 163 r 162 163 r s 164 165 r 164 165 r s a 166 167 r 160 161 r a 166 167 r 160 161 r a s a 162 163 r 164 165 r a 162 163 r 164 165 r a s 166 167 r 160 161 r a 166 167 r 134 a s a s r 46 r"
private theorem cover10 : FastCover.check (fun j=>(boxes.get j).region) tile10 ⟨⟨2684354560,3221225472⟩,⟨0,4294967296⟩,⟨3758096384,4026531840⟩,⟨0,1073741824⟩⟩=true := by decide +kernel
private noncomputable def tile11 : Tree := centroidTree% "80 172 173 r 172 173 r s 174 175 r 174 175 r s a 168 169 r 170 171 r a 168 169 r 170 171 r a s a 172 173 r 174 175 r a 172 173 r 174 175 r a s 168 169 r 170 171 r a 168 169 r 109 a s a s r"
private theorem cover11 : FastCover.check (fun j=>(boxes.get j).region) tile11 ⟨⟨2147483648,2684354560⟩,⟨0,2147483648⟩,⟨4026531840,4294967296⟩,⟨0,1073741824⟩⟩=true := by decide +kernel
private noncomputable def tile12 : Tree := centroidTree% "79 162 163 r 164 165 r a 162 163 r 135 a s 136 134 a 93 s a 137 135 a 109 s 93 a s r"
private theorem cover12 : FastCover.check (fun j=>(boxes.get j).region) tile12 ⟨⟨2684354560,3221225472⟩,⟨0,2147483648⟩,⟨4026531840,4294967296⟩,⟨0,1073741824⟩⟩=true := by decide +kernel
private noncomputable def tile13 : Tree := centroidTree% "46"
private theorem cover13 : FastCover.check (fun j=>(boxes.get j).region) tile13 ⟨⟨2147483648,3221225472⟩,⟨2147483648,4294967296⟩,⟨4026531840,4294967296⟩,⟨0,1073741824⟩⟩=true := by decide +kernel
private noncomputable def tile14 : Tree := centroidTree% "94 95 r 57 110 138 139 a s r s 96 57 111 r s 97 57 112 r s a a 34 r 98 99 r 98 100 r a 57 101 r 57 100 r a s 34 r a"
private theorem cover14 : FastCover.check (fun j=>(boxes.get j).region) tile14 ⟨⟨3221225472,4294967296⟩,⟨0,4294967296⟩,⟨3221225472,3489660928⟩,⟨0,1073741824⟩⟩=true := by decide +kernel
private noncomputable def tile15 : Tree := centroidTree% "57"
private theorem cover15 : FastCover.check (fun j=>(boxes.get j).region) tile15 ⟨⟨3221225472,4294967296⟩,⟨0,1073741824⟩,⟨3489660928,3758096384⟩,⟨0,1073741824⟩⟩=true := by decide +kernel
private noncomputable def tile16 : Tree := centroidTree% "138 176 177 r a 176 178 r 176 177 r a s 176 178 r 176 177 r a 176 178 r 176 177 r a s s 179 180 r 181 182 r a 179 180 r 181 182 r a s 179 180 r 181 182 r a 179 180 r 140 a s s a"
private theorem cover16 : FastCover.check (fun j=>(boxes.get j).region) tile16 ⟨⟨3221225472,3758096384⟩,⟨1073741824,2147483648⟩,⟨3489660928,3758096384⟩,⟨0,1073741824⟩⟩=true := by decide +kernel
private noncomputable def tile17 : Tree := centroidTree% "141 142 a 183 184 r 143 a s 113 114 s a 144 102 a 115 s 102 a s"
private theorem cover17 : FastCover.check (fun j=>(boxes.get j).region) tile17 ⟨⟨3758096384,4294967296⟩,⟨1073741824,2147483648⟩,⟨3489660928,3758096384⟩,⟨0,1073741824⟩⟩=true := by decide +kernel
private noncomputable def tile18 : Tree := centroidTree% "34"
private theorem cover18 : FastCover.check (fun j=>(boxes.get j).region) tile18 ⟨⟨3221225472,4294967296⟩,⟨2147483648,4294967296⟩,⟨3489660928,3758096384⟩,⟨0,1073741824⟩⟩=true := by decide +kernel
private noncomputable def tile19 : Tree := centroidTree% "57 176 58 r 176 58 r a 176 58 r 145 a s 146 140 a 116 s a 147 103 a 117 s 103 a s r 58 r 59 60 r s 61 62 r 61 62 r s a"
private theorem cover19 : FastCover.check (fun j=>(boxes.get j).region) tile19 ⟨⟨3221225472,4294967296⟩,⟨0,4294967296⟩,⟨3758096384,4294967296⟩,⟨0,1073741824⟩⟩=true := by decide +kernel
private noncomputable def tile20 : Tree := centroidTree% "28 29 a 47 48 a 47 81 s 63 r 48 a s 30 a s 22 23 s a"
private theorem cover20 : FastCover.check (fun j=>(boxes.get j).region) tile20 ⟨⟨4294967296,8589934592⟩,⟨0,4294967296⟩,⟨2147483648,3221225472⟩,⟨0,1073741824⟩⟩=true := by decide +kernel
private noncomputable def tile21 : Tree := centroidTree% "89 90 a 104 105 r 91 a s 82 65 s a 64 65 a s 34 r 66 67 r 66 67 r s 49 68 69 r s a a 64 63 r 65 70 r a 64 63 r 65 70 r a s 66 67 r 68 69 r a 66 67 r 68 69 r a s a s"
private theorem cover21 : FastCover.check (fun j=>(boxes.get j).region) tile21 ⟨⟨4294967296,6442450944⟩,⟨0,4294967296⟩,⟨3221225472,4294967296⟩,⟨0,1073741824⟩⟩=true := by decide +kernel
private noncomputable def tile22 : Tree := centroidTree% "50 51 a 71 72 r 73 74 r a s 71 72 r 52 a 35 s s 36 75 76 r 53 a s 31 s a"
private theorem cover22 : FastCover.check (fun j=>(boxes.get j).region) tile22 ⟨⟨6442450944,8589934592⟩,⟨0,4294967296⟩,⟨3221225472,4294967296⟩,⟨0,1073741824⟩⟩=true := by decide +kernel
private noncomputable def tile23 : Tree := centroidTree% "15 16 a 37 38 s 39 40 s a 24 s 32 33 a 25 s a s 7 17 18 a s a"
private theorem cover23 : FastCover.check (fun j=>(boxes.get j).region) tile23 ⟨⟨8589934592,17179869184⟩,⟨0,4294967296⟩,⟨2147483648,4294967296⟩,⟨0,1073741824⟩⟩=true := by decide +kernel
private noncomputable def tile24 : Tree := centroidTree% "19 1 s 19 1 s a 19 1 s 19 1 s a a 1 s 8 9 s 10 11 s a s 19 19 41 42 s 41 43 s a a a 2 s 2 s 3 4 a s a"
private theorem cover24 : FastCover.check (fun j=>(boxes.get j).region) tile24 ⟨⟨17179869184,34359738368⟩,⟨0,4294967296⟩,⟨0,4294967296⟩,⟨0,1073741824⟩⟩=true := by decide +kernel
private theorem geometry : stage.geometry=true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨cover0,(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨cover1,(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨cover2,(Bool.and_eq_true_iff.mpr ⟨cover3,(Bool.and_eq_true_iff.mpr ⟨cover4,(Bool.and_eq_true_iff.mpr ⟨cover5,cover6⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨cover7,cover8⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨cover9,cover10⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨cover11,cover12⟩),cover13⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨cover14,(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨cover15,(Bool.and_eq_true_iff.mpr ⟨cover16,cover17⟩)⟩),cover18⟩)⟩),cover19⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨cover20,(Bool.and_eq_true_iff.mpr ⟨cover21,cover22⟩)⟩)⟩),cover23⟩)⟩),cover24⟩)
theorem verified : SlabExcludes 36 U₀ (8192/65536) (16384/65536) :=
  stage.excludes U₀ ordinaryRows logRows (by decide +kernel) geometry numeric

end Borcea.LowDegreeCover.MiddlePanels.Degree37.Stage3
