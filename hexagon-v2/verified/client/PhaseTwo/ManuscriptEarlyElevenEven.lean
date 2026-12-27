import PhaseTwo.ManuscriptEarlyElevenFixed

/-! # Commuting representatives of orthogonal roots -/

namespace PhaseTwo.Manuscript.Parabolic
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.FaceData CharTwo.Extension2C.ParabolicSubalgebra CharTwo.Lattice
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b c : F.P}

open CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.Rigidity
open CharTwo.Extension2C.ParabolicNonzeroWeights

theorem braid_two (rank : d.RootRank) (hd : d.NoDouble)
    (hb : b ∈ d.roots) (hx : pair b (d.coroot a) = 0)
    (r : d.Root a) (s : d.Root b) : r.n * s.n = s.n * r.n :=
  commutes_root rank hd r.implements (Root.n_sq r) hb
    (by rw [d.reflection_apply,hx,zero_smul,sub_zero]) s

end
end PhaseTwo.Manuscript.Parabolic
