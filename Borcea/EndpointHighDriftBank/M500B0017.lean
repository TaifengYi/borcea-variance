import Borcea.EndpointHighDriftRows

namespace Borcea.HighDrift.Bank500

theorem r171 : Check ⟨⟨⟨(339/400),(173/160)⟩,⟨0,(1/4)⟩,⟨(7/20),(11/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.void _ (43/80) (by decide +kernel) (by decide +kernel)

theorem r172 : Check ⟨⟨⟨(173/160),(263/200)⟩,⟨0,(1/4)⟩,⟨(7/20),(11/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.ordinary,16,8,(37/80),(21/40),(289/5000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r170 : Check ⟨⟨⟨(339/400),(263/200)⟩,⟨0,(1/4)⟩,⟨(7/20),(11/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (173/160) r171 r172

theorem r175 : Check ⟨⟨⟨(339/400),(48219/50000)⟩,⟨(1/4),(1/2)⟩,⟨(7/20),(11/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.ordinary,32,25,(47/80),(371/500),(731/10000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r176 : Check ⟨⟨⟨(48219/50000),(173/160)⟩,⟨(1/4),(1/2)⟩,⟨(7/20),(11/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.ordinary,32,26,(43/80),(371/500),(87/1250),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r174 : Check ⟨⟨⟨(339/400),(173/160)⟩,⟨(1/4),(1/2)⟩,⟨(7/20),(11/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (48219/50000) r175 r176

theorem r177 : Check ⟨⟨⟨(173/160),(263/200)⟩,⟨(1/4),(1/2)⟩,⟨(7/20),(11/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.ordinary,128,107,0,(371/500),(27/400),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r173 : Check ⟨⟨⟨(339/400),(263/200)⟩,⟨(1/4),(1/2)⟩,⟨(7/20),(11/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (173/160) r174 r177

theorem r169 : Check ⟨⟨⟨(339/400),(263/200)⟩,⟨0,(1/2)⟩,⟨(7/20),(11/20)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (1/4) r170 r173

theorem r178 : Check ⟨⟨⟨(339/400),(263/200)⟩,⟨0,(1/2)⟩,⟨(11/20),(3/4)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.ordinary,128,107,0,(867/1000),(79/2000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r168 : Check ⟨⟨⟨(339/400),(263/200)⟩,⟨0,(1/2)⟩,⟨(7/20),(3/4)⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .ratio (11/20) r169 r178

theorem r179 : Check ⟨⟨⟨(339/400),(263/200)⟩,⟨0,(1/2)⟩,⟨(3/4),4⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.ordinary,32,27,0,1,(79/2000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r167 : Check ⟨⟨⟨(339/400),(263/200)⟩,⟨0,(1/2)⟩,⟨(7/20),4⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .ratio (3/4) r168 r179

theorem r182 : Check ⟨⟨⟨(339/400),(173/160)⟩,⟨(1/2),(3/4)⟩,⟨(7/20),4⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,64,57,0,1,(1059/10000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r183 : Check ⟨⟨⟨(173/160),(263/200)⟩,⟨(1/2),(3/4)⟩,⟨(7/20),4⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,32,29,0,1,(1351/10000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r181 : Check ⟨⟨⟨(339/400),(263/200)⟩,⟨(1/2),(3/4)⟩,⟨(7/20),4⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (173/160) r182 r183

theorem r185 : Check ⟨⟨⟨(339/400),(263/200)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),4⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,32,29,0,1,(1589/10000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r187 : Check ⟨⟨⟨(339/400),(263/200)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),4⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.gaussian,32,29,0,1,(1853/10000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r189 : Check ⟨⟨⟨(339/400),(173/160)⟩,⟨(15/16),1⟩,⟨(7/20),4⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.radial,128,123,0,1,(993/5000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r190 : Check ⟨⟨⟨(173/160),(263/200)⟩,⟨(15/16),1⟩,⟨(7/20),4⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.ok _ ⟨.radial,32,31,0,1,(1267/5000),0,1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r188 : Check ⟨⟨⟨(339/400),(263/200)⟩,⟨(15/16),1⟩,⟨(7/20),4⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .radius (173/160) r189 r190

theorem r186 : Check ⟨⟨⟨(339/400),(263/200)⟩,⟨(7/8),1⟩,⟨(7/20),4⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (15/16) r187 r188

theorem r184 : Check ⟨⟨⟨(339/400),(263/200)⟩,⟨(3/4),1⟩,⟨(7/20),4⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (7/8) r185 r186

theorem r180 : Check ⟨⟨⟨(339/400),(263/200)⟩,⟨(1/2),1⟩,⟨(7/20),4⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (3/4) r181 r184

theorem r166 : Check ⟨⟨⟨(339/400),(263/200)⟩,⟨0,1⟩,⟨(7/20),4⟩,⟨500,1000⟩,⟨0,1⟩⟩,1,0⟩ :=
  Check.splitBox _ .second (1/2) r167 r180

end Borcea.HighDrift.Bank500
