import Borcea.MiddlePanels37.Stage1
import Borcea.MiddlePanels37.SupportChecked

namespace Borcea.LowDegreeCover.MiddlePanels.Degree37.Stage1
open FiniteExclusions FiniteCells UniformBoxes FastCover
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private noncomputable def criterion := leaf 36 (66654/65536) (64803/65536) (236645/65536) ordinaryRows logRows witness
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
private theorem numeric : stage.numeric ordinaryRows logRows=true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨valid0,(Bool.and_eq_true_iff.mpr ⟨valid1,valid2⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨valid3,valid4⟩),(Bool.and_eq_true_iff.mpr ⟨valid5,valid6⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨valid7,valid8⟩),(Bool.and_eq_true_iff.mpr ⟨valid9,valid10⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨valid11,valid12⟩),(Bool.and_eq_true_iff.mpr ⟨valid13,valid14⟩)⟩)⟩)⟩)
private noncomputable def tile0 : Tree := centroidTree% "0"
private theorem cover0 : FastCover.check (fun j=>(boxes.get j).region) tile0 ⟨⟨0,8589934592⟩,⟨0,4294967296⟩,⟨0,2147483648⟩,⟨0,4294967296⟩⟩=true := by decide +kernel
private noncomputable def tile1 : Tree := centroidTree% "13 18 13 28 13 41 a s a s a"
private theorem cover1 : FastCover.check (fun j=>(boxes.get j).region) tile1 ⟨⟨0,4294967296⟩,⟨0,4294967296⟩,⟨2147483648,3221225472⟩,⟨0,4294967296⟩⟩=true := by decide +kernel
private noncomputable def tile2 : Tree := centroidTree% "19 24 29 24 66 78 98 99 a 98 99 a s r a 24 78 100 121 122 r s r a 78 123 124 r 123 124 r s r 78 125 126 r 125 126 149 150 a s r s r a a s 54 79 80 r 81 80 r a s r a s a s"
private theorem cover2 : FastCover.check (fun j=>(boxes.get j).region) tile2 ⟨⟨0,2147483648⟩,⟨0,4294967296⟩,⟨3221225472,4294967296⟩,⟨0,4294967296⟩⟩=true := by decide +kernel
private noncomputable def tile3 : Tree := centroidTree% "42 55 67 68 a s 30 r a 19 42 74 93 101 102 a s r s 30 r a 67 57 103 104 a 103 104 a s r s 30 r 57 68 105 106 a s r 57 105 106 a 105 106 a s r s 30 r a a s"
private theorem cover3 : FastCover.check (fun j=>(boxes.get j).region) tile3 ⟨⟨2147483648,3221225472⟩,⟨0,4294967296⟩,⟨3221225472,3758096384⟩,⟨0,4294967296⟩⟩=true := by decide +kernel
private noncomputable def tile4 : Tree := centroidTree% "69 70 a 71 46 82 r a s 56 46 83 r 72 a s a 46 84 82 a 107 108 a 107 127 128 r a s 94 129 130 r 109 a s a s 73 85 86 a s a r s 30 r"
private theorem cover4 : FastCover.check (fun j=>(boxes.get j).region) tile4 ⟨⟨3221225472,4294967296⟩,⟨0,4294967296⟩,⟨3221225472,3758096384⟩,⟨0,4294967296⟩⟩=true := by decide +kernel
private noncomputable def tile5 : Tree := centroidTree% "74 95 110 111 a s r 74 110 111 a 110 111 a s r s 74 101 102 a 101 102 a s r 74 101 102 a 101 102 a s r s a 47 r"
private theorem cover5 : FastCover.check (fun j=>(boxes.get j).region) tile5 ⟨⟨2147483648,2684354560⟩,⟨0,4294967296⟩,⟨3758096384,4026531840⟩,⟨0,4294967296⟩⟩=true := by decide +kernel
private noncomputable def tile6 : Tree := centroidTree% "57 103 104 a 103 104 a s 103 131 132 r a 112 131 132 r a s s 105 113 a 127 133 r 127 134 r a s 127 133 r 127 134 r a 127 133 r 114 a s s a r 48 r"
private theorem cover6 : FastCover.check (fun j=>(boxes.get j).region) tile6 ⟨⟨2684354560,3221225472⟩,⟨0,4294967296⟩,⟨3758096384,4026531840⟩,⟨0,4294967296⟩⟩=true := by decide +kernel
private noncomputable def tile7 : Tree := centroidTree% "74 110 111 a r 74 110 115 a r s 74 101 131 135 r a 136 137 r 131 135 r a s r a 74 87 138 138 151 152 a s s 139 139 153 154 r 155 156 r a s s a 116 137 145 s 140 a s a r r s"
private theorem cover7 : FastCover.check (fun j=>(boxes.get j).region) tile7 ⟨⟨2147483648,2684354560⟩,⟨0,2147483648⟩,⟨4026531840,4294967296⟩,⟨0,4294967296⟩⟩=true := by decide +kernel
private noncomputable def tile8 : Tree := centroidTree% "57 131 141 r 131 132 r a 131 141 r 117 a s 76 a r 75 76 a s"
private theorem cover8 : FastCover.check (fun j=>(boxes.get j).region) tile8 ⟨⟨2684354560,3221225472⟩,⟨0,2147483648⟩,⟨4026531840,4294967296⟩,⟨0,4294967296⟩⟩=true := by decide +kernel
private noncomputable def tile9 : Tree := centroidTree% "47 88 80 r 89 80 r a s 48 77 90 118 60 142 r a 60 142 r 60 142 r a a s r s a"
private theorem cover9 : FastCover.check (fun j=>(boxes.get j).region) tile9 ⟨⟨2147483648,3221225472⟩,⟨2147483648,4294967296⟩,⟨4026531840,4294967296⟩,⟨0,4294967296⟩⟩=true := by decide +kernel
private noncomputable def tile10 : Tree := centroidTree% "46 127 143 r 127 128 r a 127 143 r 119 a s 91 a 92 91 a s r 49 r 50 51 r a"
private theorem cover10 : FastCover.check (fun j=>(boxes.get j).region) tile10 ⟨⟨3221225472,4294967296⟩,⟨0,4294967296⟩,⟨3758096384,4026531840⟩,⟨0,4294967296⟩⟩=true := by decide +kernel
private noncomputable def tile11 : Tree := centroidTree% "43"
private theorem cover11 : FastCover.check (fun j=>(boxes.get j).region) tile11 ⟨⟨3221225472,4294967296⟩,⟨0,2147483648⟩,⟨4026531840,4294967296⟩,⟨0,4294967296⟩⟩=true := by decide +kernel
private noncomputable def tile12 : Tree := centroidTree% "58 59 a"
private theorem cover12 : FastCover.check (fun j=>(boxes.get j).region) tile12 ⟨⟨3221225472,4294967296⟩,⟨2147483648,3221225472⟩,⟨4026531840,4294967296⟩,⟨0,4294967296⟩⟩=true := by decide +kernel
private noncomputable def tile13 : Tree := centroidTree% "60"
private theorem cover13 : FastCover.check (fun j=>(boxes.get j).region) tile13 ⟨⟨3221225472,4294967296⟩,⟨3221225472,3758096384⟩,⟨4026531840,4294967296⟩,⟨0,4294967296⟩⟩=true := by decide +kernel
private noncomputable def tile14 : Tree := centroidTree% "49 49 146 147 s 146 147 120 157 r a s a s 49 146 120 157 r 120 157 r a s 146 120 157 r 120 157 r a s a s a s"
private theorem cover14 : FastCover.check (fun j=>(boxes.get j).region) tile14 ⟨⟨3221225472,3758096384⟩,⟨3758096384,4294967296⟩,⟨4026531840,4294967296⟩,⟨0,4294967296⟩⟩=true := by decide +kernel
private noncomputable def tile15 : Tree := centroidTree% "51 51 146 120 157 r 120 157 r a s 146 120 157 r 120 157 r a s a s 51 146 120 157 r 120 157 r a s 146 120 157 r 120 157 r a s a s a s"
private theorem cover15 : FastCover.check (fun j=>(boxes.get j).region) tile15 ⟨⟨3758096384,4294967296⟩,⟨3758096384,4294967296⟩,⟨4026531840,4294967296⟩,⟨0,4294967296⟩⟩=true := by decide +kernel
private noncomputable def tile16 : Tree := centroidTree% "18 25 a 31 32 s 26 a s 14 a"
private theorem cover16 : FastCover.check (fun j=>(boxes.get j).region) tile16 ⟨⟨4294967296,8589934592⟩,⟨0,4294967296⟩,⟨2147483648,3221225472⟩,⟨0,4294967296⟩⟩=true := by decide +kernel
private noncomputable def tile17 : Tree := centroidTree% "61 62 s 52 a 53 52 a s 33 a 34 33 a s 20 a"
private theorem cover17 : FastCover.check (fun j=>(boxes.get j).region) tile17 ⟨⟨4294967296,8589934592⟩,⟨0,2147483648⟩,⟨3221225472,4294967296⟩,⟨0,4294967296⟩⟩=true := by decide +kernel
private noncomputable def tile18 : Tree := centroidTree% "21"
private theorem cover18 : FastCover.check (fun j=>(boxes.get j).region) tile18 ⟨⟨4294967296,8589934592⟩,⟨2147483648,4294967296⟩,⟨3221225472,3758096384⟩,⟨0,4294967296⟩⟩=true := by decide +kernel
private noncomputable def tile19 : Tree := centroidTree% "21"
private theorem cover19 : FastCover.check (fun j=>(boxes.get j).region) tile19 ⟨⟨4294967296,6442450944⟩,⟨2147483648,4294967296⟩,⟨3758096384,4026531840⟩,⟨0,4294967296⟩⟩=true := by decide +kernel
private noncomputable def tile20 : Tree := centroidTree% "44"
private theorem cover20 : FastCover.check (fun j=>(boxes.get j).region) tile20 ⟨⟨4294967296,6442450944⟩,⟨2147483648,4294967296⟩,⟨4026531840,4160749568⟩,⟨0,4294967296⟩⟩=true := by decide +kernel
private noncomputable def tile21 : Tree := centroidTree% "63"
private theorem cover21 : FastCover.check (fun j=>(boxes.get j).region) tile21 ⟨⟨4294967296,5368709120⟩,⟨2147483648,3221225472⟩,⟨4160749568,4294967296⟩,⟨0,4294967296⟩⟩=true := by decide +kernel
private noncomputable def tile22 : Tree := centroidTree% "44 96 120 146 158 157 161 162 r a s 158 163 162 r 164 162 r a s a s 146 158 165 162 r 166 162 r a s 158 167 162 r 168 162 r a s a s a 146 158 169 162 r 159 a s 158 159 s a s 146 158 160 s 148 a s a a r r 144 146 148 s r 97 a 97 a a s"
private theorem cover22 : FastCover.check (fun j=>(boxes.get j).region) tile22 ⟨⟨4294967296,5368709120⟩,⟨3221225472,4294967296⟩,⟨4160749568,4294967296⟩,⟨0,4294967296⟩⟩=true := by decide +kernel
private noncomputable def tile23 : Tree := centroidTree% "64 65 a"
private theorem cover23 : FastCover.check (fun j=>(boxes.get j).region) tile23 ⟨⟨5368709120,6442450944⟩,⟨2147483648,4294967296⟩,⟨4160749568,4294967296⟩,⟨0,4294967296⟩⟩=true := by decide +kernel
private noncomputable def tile24 : Tree := centroidTree% "21 45 s 35 a"
private theorem cover24 : FastCover.check (fun j=>(boxes.get j).region) tile24 ⟨⟨6442450944,8589934592⟩,⟨2147483648,4294967296⟩,⟨3758096384,4294967296⟩,⟨0,4294967296⟩⟩=true := by decide +kernel
private noncomputable def tile25 : Tree := centroidTree% "5 15 16 a s 5 6 s a 7 36 37 s 27 a 22 a 23 22 a s s 6 8 s a s"
private theorem cover25 : FastCover.check (fun j=>(boxes.get j).region) tile25 ⟨⟨8589934592,17179869184⟩,⟨0,4294967296⟩,⟨0,4294967296⟩,⟨0,4294967296⟩⟩=true := by decide +kernel
private noncomputable def tile26 : Tree := centroidTree% "5 17 1 s a 17 1 s 17 1 s a a 1 s 9 10 s 11 12 s a s 17 17 38 39 s 38 40 s a a a 2 s 2 s 3 4 a s a"
private theorem cover26 : FastCover.check (fun j=>(boxes.get j).region) tile26 ⟨⟨17179869184,34359738368⟩,⟨0,4294967296⟩,⟨0,4294967296⟩,⟨0,4294967296⟩⟩=true := by decide +kernel
private theorem geometry : stage.geometry=true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨cover0,(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨cover1,(Bool.and_eq_true_iff.mpr ⟨cover2,(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨cover3,cover4⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨cover5,cover6⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨cover7,cover8⟩),cover9⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨cover10,(Bool.and_eq_true_iff.mpr ⟨cover11,(Bool.and_eq_true_iff.mpr ⟨cover12,(Bool.and_eq_true_iff.mpr ⟨cover13,(Bool.and_eq_true_iff.mpr ⟨cover14,cover15⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨cover16,(Bool.and_eq_true_iff.mpr ⟨cover17,(Bool.and_eq_true_iff.mpr ⟨cover18,(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨cover19,(Bool.and_eq_true_iff.mpr ⟨cover20,(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨cover21,cover22⟩),cover23⟩)⟩)⟩),cover24⟩)⟩)⟩)⟩)⟩)⟩),cover25⟩),cover26⟩)
theorem verified : SlabExcludes 36 U₀ (32768/65536) (65536/65536) :=
  stage.excludes U₀ ordinaryRows logRows (by decide +kernel) geometry numeric

end Borcea.LowDegreeCover.MiddlePanels.Degree37.Stage1
