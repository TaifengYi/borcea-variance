import Borcea.MiddlePanels37.Stage2
import Borcea.MiddlePanels37.SupportChecked

namespace Borcea.LowDegreeCover.MiddlePanels.Degree37.Stage2
open FiniteExclusions FiniteCells UniformBoxes FastCover
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private noncomputable def criterion := leaf 36 (68160/65536) (66267/65536) (236645/65536) ordinaryRows logRows witness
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
private theorem numeric : stage.numeric ordinaryRows logRows=true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨valid0,(Bool.and_eq_true_iff.mpr ⟨valid1,valid2⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨valid3,valid4⟩),(Bool.and_eq_true_iff.mpr ⟨valid5,valid6⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨valid7,(Bool.and_eq_true_iff.mpr ⟨valid8,valid9⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨valid10,valid11⟩),(Bool.and_eq_true_iff.mpr ⟨valid12,valid13⟩)⟩)⟩)⟩)
private noncomputable def tile0 : Tree := centroidTree% "0"
private theorem cover0 : FastCover.check (fun j=>(boxes.get j).region) tile0 ⟨⟨0,8589934592⟩,⟨0,4294967296⟩,⟨0,2147483648⟩,⟨0,2147483648⟩⟩=true := by decide +kernel
private noncomputable def tile1 : Tree := centroidTree% "13 18 13 30 73 13 78 a s 51 r 74 75 s 52 r a s a s a"
private theorem cover1 : FastCover.check (fun j=>(boxes.get j).region) tile1 ⟨⟨0,4294967296⟩,⟨0,4294967296⟩,⟨2147483648,3221225472⟩,⟨0,2147483648⟩⟩=true := by decide +kernel
private noncomputable def tile2 : Tree := centroidTree% "19 24 24 53 79 88 79 106 a 79 106 a s s a 103 107 108 a s 109 106 a 109 106 a s a 107 131 132 r s 108 159 160 161 a s 133 r s a 134 135 r 136 135 r s 137 138 r 137 138 r s a a s s r 44 r a a s"
private theorem cover2 : FastCover.check (fun j=>(boxes.get j).region) tile2 ⟨⟨0,2147483648⟩,⟨0,4294967296⟩,⟨3221225472,4294967296⟩,⟨0,2147483648⟩⟩=true := by decide +kernel
private noncomputable def tile3 : Tree := centroidTree% "45 54 80 76 89 r s 32 r a a 19 82 45 110 92 a s r 82 110 92 a 110 92 a s r s 46 r a 76 111 112 a 111 112 a s r 76 111 112 a 111 112 a s r s 90 76 90 113 s r s 91 76 91 139 140 r s r s a a 32 r a s"
private theorem cover3 : FastCover.check (fun j=>(boxes.get j).region) tile3 ⟨⟨2147483648,3221225472⟩,⟨0,4294967296⟩,⟨3221225472,3758096384⟩,⟨0,2147483648⟩⟩=true := by decide +kernel
private noncomputable def tile4 : Tree := centroidTree% "82 114 115 a 114 115 a s r 82 114 115 a 114 115 a s r s 81 92 82 116 141 142 r s r s a a 46 r"
private theorem cover4 : FastCover.check (fun j=>(boxes.get j).region) tile4 ⟨⟨2147483648,2684354560⟩,⟨0,4294967296⟩,⟨3758096384,4026531840⟩,⟨0,2147483648⟩⟩=true := by decide +kernel
private noncomputable def tile5 : Tree := centroidTree% "76 111 143 144 r a 117 143 144 r a s 143 145 r 143 144 r a 143 145 r 143 144 r a s s 139 146 r 139 140 r a 139 146 r 139 140 r a s 139 146 r 139 140 r a 139 146 r 118 a s s a r 46 r"
private theorem cover5 : FastCover.check (fun j=>(boxes.get j).region) tile5 ⟨⟨2684354560,3221225472⟩,⟨0,4294967296⟩,⟨3758096384,4026531840⟩,⟨0,2147483648⟩⟩=true := by decide +kernel
private noncomputable def tile6 : Tree := centroidTree% "82 114 119 a 120 147 148 r a s 141 149 r 141 142 r a 141 149 r 141 142 r a s a r 82 147 150 r 147 148 r a 147 150 r 147 148 r a s 141 149 r 141 142 r a 141 149 r 121 a s a r s"
private theorem cover6 : FastCover.check (fun j=>(boxes.get j).region) tile6 ⟨⟨2147483648,2684354560⟩,⟨0,2147483648⟩,⟨4026531840,4294967296⟩,⟨0,2147483648⟩⟩=true := by decide +kernel
private noncomputable def tile7 : Tree := centroidTree% "76 143 145 r 143 144 r a 143 145 r 122 a s 123 118 a 94 s a 93 94 a s r"
private theorem cover7 : FastCover.check (fun j=>(boxes.get j).region) tile7 ⟨⟨2684354560,3221225472⟩,⟨0,2147483648⟩,⟨4026531840,4294967296⟩,⟨0,2147483648⟩⟩=true := by decide +kernel
private noncomputable def tile8 : Tree := centroidTree% "46"
private theorem cover8 : FastCover.check (fun j=>(boxes.get j).region) tile8 ⟨⟨2147483648,3221225472⟩,⟨2147483648,4294967296⟩,⟨4026531840,4294967296⟩,⟨0,2147483648⟩⟩=true := by decide +kernel
private noncomputable def tile9 : Tree := centroidTree% "83 55 95 r s 32 r 96 97 r 55 97 r s 32 r a 84 85 a 55 98 r 55 99 r a s 32 r a"
private theorem cover9 : FastCover.check (fun j=>(boxes.get j).region) tile9 ⟨⟨3221225472,4294967296⟩,⟨0,4294967296⟩,⟨3221225472,3489660928⟩,⟨0,2147483648⟩⟩=true := by decide +kernel
private noncomputable def tile10 : Tree := centroidTree% "55 124 125 a 124 125 a s 151 152 r 153 154 r a 151 152 r 153 154 r a s s 104 126 127 a s 155 156 r 157 158 r a 155 156 r 128 a s s a 98 105 s 99 a 100 101 a s a r 32 r"
private theorem cover10 : FastCover.check (fun j=>(boxes.get j).region) tile10 ⟨⟨3221225472,4294967296⟩,⟨0,4294967296⟩,⟨3489660928,3758096384⟩,⟨0,2147483648⟩⟩=true := by decide +kernel
private noncomputable def tile11 : Tree := centroidTree% "55 151 152 r 153 154 r a 151 152 r 129 a s 102 a 130 129 a 56 s 102 a s r 51 r 56 51 r s 57 52 r 57 52 r s a"
private theorem cover11 : FastCover.check (fun j=>(boxes.get j).region) tile11 ⟨⟨3221225472,4294967296⟩,⟨0,4294967296⟩,⟨3758096384,4294967296⟩,⟨0,2147483648⟩⟩=true := by decide +kernel
private noncomputable def tile12 : Tree := centroidTree% "18 25 a 31 47 48 a s 26 a s 77 86 87 a s 58 a 59 60 a s 32 r 33 61 62 r 63 64 r a s a 59 65 r 60 66 r a 59 65 r 60 66 r a s 61 62 r 63 64 r a 61 62 r 63 64 r a s a s s"
private theorem cover12 : FastCover.check (fun j=>(boxes.get j).region) tile12 ⟨⟨4294967296,6442450944⟩,⟨0,4294967296⟩,⟨2147483648,4294967296⟩,⟨0,2147483648⟩⟩=true := by decide +kernel
private noncomputable def tile13 : Tree := centroidTree% "20 21 s 34 67 68 r 69 70 r a s 67 68 r 49 a 35 s s 36 71 72 r 50 a s 27 s a s"
private theorem cover13 : FastCover.check (fun j=>(boxes.get j).region) tile13 ⟨⟨6442450944,8589934592⟩,⟨0,4294967296⟩,⟨2147483648,4294967296⟩,⟨0,2147483648⟩⟩=true := by decide +kernel
private noncomputable def tile14 : Tree := centroidTree% "5 14 6 a s 5 6 s a 7 8 a 37 38 s 39 40 s a 22 s 28 29 a 23 s a 15 16 a a s s"
private theorem cover14 : FastCover.check (fun j=>(boxes.get j).region) tile14 ⟨⟨8589934592,17179869184⟩,⟨0,4294967296⟩,⟨0,4294967296⟩,⟨0,2147483648⟩⟩=true := by decide +kernel
private noncomputable def tile15 : Tree := centroidTree% "5 17 1 s a 17 1 s 17 1 s a a 1 s 9 10 s 11 12 s a s 17 17 41 42 s 41 43 s a a a 2 s 2 s 3 4 a s a"
private theorem cover15 : FastCover.check (fun j=>(boxes.get j).region) tile15 ⟨⟨17179869184,34359738368⟩,⟨0,4294967296⟩,⟨0,4294967296⟩,⟨0,2147483648⟩⟩=true := by decide +kernel
private theorem geometry : stage.geometry=true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨cover0,(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨cover1,(Bool.and_eq_true_iff.mpr ⟨cover2,(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨cover3,(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨cover4,cover5⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨cover6,cover7⟩),cover8⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨cover9,cover10⟩),cover11⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨cover12,cover13⟩)⟩)⟩),cover14⟩),cover15⟩)
theorem verified : SlabExcludes 36 U₀ (16384/65536) (32768/65536) :=
  stage.excludes U₀ ordinaryRows logRows (by decide +kernel) geometry numeric

end Borcea.LowDegreeCover.MiddlePanels.Degree37.Stage2
