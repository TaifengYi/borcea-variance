import Borcea.QuarticScalarData.Tables

namespace Borcea.LowDegreeCover.QuarticScalar

open FiniteCells
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private def tree58 : Tree := lowDegreeTree%
  "335879 319495 a 335883 335883 335883 r s 335883 335883 335883 r s m 319499 4100 4101 r s 319499 4100 4101 r s m a r 4100 4100 335883 r 4100 s 4100 335883 r 4100 s m 4100 a r s 335879 319495 a 335883 401415 4100 a 335883 r s 335883 401415 4100 a 335883 r s m 319499 4100 4101 r s 319499 4101 r 4100 4101 r s m a r 4100 4100 335883 r 4100 s 4100 4100 4100"
  "a r 4100 s m 4100 a r s m 4100 4100 a 339979 4100 s 339979 4100 s m 4101 a r 4100 s 4100 4100 a 4100 4100 a 4101 r 4100 s 4100 4100 a 4101 r 4100 s m 4101 a r 4100 s m a 4101 335883 4101 a 4101 r s 4101 335883 4101 4100 s m 4101 a 4101 r s m 4101 a r 4100 s 335879 319495 a 335883 401415 4100 a 335883 r s 335883"
  "335883 r 401415 4100 a 335883 r s m 405511 319495 a 4101 r 4100 4101 r s 405511 319495 a 4101 r 4100 4101 r s m a r 4100 4100 4100 4100 a r 4100 s 4100 4100 4100 a r 4100 s m 4100 a r s 335879 319495 a 401415 335879 a 335883 r 401415 4100 a 335883 r s 401415 335879 a 335883 r 401415 4100 a 401419 401419 4100 4101 r s m 4101 4100 s 4101 4100 s"
  "m a r s m 405511 319495 a 4101 r 4100 4101 r s 405511 319495 a 4101 r 4100 4101 r s m a r 4100 4100 4100 4100 a r 4100 s 4100 4100 4100 a r 4100 s m 4100 a r s m 4100 4100 a 4100 4100 a 4101 r 4100 s 4100 4100 a 4101 r 4100 s m 4101 a r 4100 s 4100 4100 a 4100 4100 a 4101 r 4100 s 4100 4100 a 4101 r"
  "4100 s m 4101 a r 4100 s m a 4101 4101 4100 s 4101 4100 s m 4101 a 4101 r s 4101 4101 4100 s 4101 4100 s m 4101 a 4101 r s m 4101 a r 4100 s m"

theorem tile58 : Covered ⟨⟨(105/64),(55/32)⟩,⟨(3/4),(13/16)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),1⟩⟩ :=
  of_checks logs tree58 _ (by decide +kernel)

private def tree59 : Tree := lowDegreeTree%
  "4101"

theorem tile59 : Covered ⟨⟨(25/16),(55/32)⟩,⟨(13/16),(7/8)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),1⟩⟩ :=
  of_checks logs tree59 _ (by decide +kernel)

private def tree60 : Tree := lowDegreeTree%
  "4101 4101 344071 4100 a 4101 r s 4101 344071 4100 a 4101 r s m 4101 a 4101 r s 4101 4101 344071 4100 a 4101 r s 4101 344071 4100 a 4101 r s m 4101 a 4101 r s m 4101 a 4101 r 4100 4101 r 4100 s 4100 4101 r 4100 s m 4100 a 4101 r 4111 s 4100 4101 r 4100 s 4100 4101 r 4100 s m 4100 a 4101 r 4111 s m 4101 4111 s"
  "4101 4111 s m a 4101 r s 4101 4101 344071 4100 a 4101 r s 4101 344071 4100 a 4101 r s m 4101 a 4101 r s 4101 4101 344071 4100 a 4101 r s 4101 344071 4100 a 4101 r s m 4101 a 4101 r s m 4101 a 4101 r 4100 4101 r 4100 s 4100 4101 r 4100 s m 4100 a 4101 r 4111 s 4100 4101 r 4100 s 4100 4101 r 4100 s m 4100 a"
  "4101 r 4111 s m 4101 4111 s 4101 4111 s m a 4101 r s m"

theorem tile60 : Covered ⟨⟨(55/32),(15/8)⟩,⟨(3/4),(7/8)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),1⟩⟩ :=
  of_checks logs tree60 _ (by decide +kernel)

private def tree61 : Tree := lowDegreeTree%
  "4097"

theorem tile61 : Covered ⟨⟨(25/16),(15/8)⟩,⟨(7/8),1⟩,⟨(5/8),(3/4)⟩,⟨(1/2),1⟩⟩ :=
  of_checks logs tree61 _ (by decide +kernel)

private def tree62 : Tree := lowDegreeTree%
  "4100 4100 a 4100 4100 a 290823 4100 a r 4111 s 4100 4100 a 290823 4100 a r 4111 s m 4100 a r 4111 s 4100 4100 a 4100 4100 a 290823 4100 a r 4111 s 4100 4100 a 290823 4100 a r 4111 s m 4100 a r 4111 s m 4111 a 290827 286731 286731 4111 s m a 286731 r 4111 s 290827 4100 s 290827 4100 s m 286731 4111 s 286731 286731 r 4111 s m a"
  "286731 r 4111 s m 4100 4111 a 4101 r 4111 s 4100 4111 a 4101 r 4111 s m a 274443 r 4111 s 290827 290827 r 4100 s 299015 290823 a 290827 r 4100 s m 286731 286731 r 4111 s 4100 4100 a 286731 r 4111 s m a 290827 286731 a r 4111 s 299015 290823 a 290827 r 4100 s 299015 290823 a 299019 290827 290827 4100 s m a r 4100 s m 4100 4100 a 303111 4100 a"
  "r 4111 s 4100 4100 a 303111 4100 a r 4111 s m a 290827 290827 s 290827 290827 290827 r s m 286731 4111 s 286731 4111 s m a r 4111 s m 4100 4111 a 4101 r 4111 s 4100 4111 a 4101 r 4111 s m a 286731 4111 s 286731 4111 s m 4101 a r 4111 s m 4111 a r"

theorem tile62 : Covered ⟨⟨(5/4),(15/8)⟩,⟨(1/2),1⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ :=
  of_checks logs tree62 _ (by decide +kernel)

private def tree63 : Tree := lowDegreeTree%
  "4097"

theorem tile63 : Covered ⟨⟨(15/8),(5/2)⟩,⟨(1/2),1⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ :=
  of_checks logs tree63 _ (by decide +kernel)

private def tree64 : Tree := lowDegreeTree%
  "4097"

theorem tile64 : Covered ⟨⟨(5/2),5⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩ :=
  of_checks logs tree64 _ (by decide +kernel)


end Borcea.LowDegreeCover.QuarticScalar
