import CharTwo.SymbolParityCentral
import CharTwo.SymbolPairScheme
import CharTwo.SymbolPairCoherence

/-! # The central homomorphism is intrinsic to the group -/

noncomputable section
namespace CharTwo.AffineGroup
set_option autoImplicit false
variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {H : AffineGroup K B} {F : G.Flag} {J : H.Flag}

namespace Isomorphism

theorem Alignment.zeta [Infinite K] {i : G.Isomorphism H} (c : i.Alignment F J)
    (b : F.Data) (d : J.Data) (z : rootsOfUnity 2 R) :
    i.hom.point (b.zeta R z) = d.zeta R z := by
  change i.hom.point (F.T.splitMap.hom R (fun k => z.val ^ b.twiceRho k)) =
    J.T.splitMap.hom R (fun j => z.val ^ d.twiceRho j)
  rw [← c.test_torus,c.twiceRho b d,c.test_cocharacter]

theorem zeta [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K B]
    (i : G.Isomorphism H) (red : H.Reductive) (b : F.Data) (d : J.Data)
    (z : rootsOfUnity 2 R) : i.hom.point (b.zeta R z) = d.zeta R z := by
  let t := i.transporter red F J
  have h := (i.matching red F J).zeta b d z
  change (conjugate t).point (i.hom.point (b.zeta R z)) = d.zeta R z at h
  rw [conjugate_point] at h
  have he := congrArg (base R t * ·) h
  rw [← mul_assoc,mul_inv_cancel_left,← (d.zeta_commute red z (base R t)).eq] at he
  exact mul_right_cancel he

end Isomorphism

theorem Flag.Data.zeta_independent [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {E : G.Flag} (d : F.Data) (red : G.Reductive) (e : E.Data) (R : Type)
    [CommRing R] [Algebra K R] : d.zeta R = e.zeta R :=
  MonoidHom.ext fun z => (Isomorphism.identity G).zeta red d e z

end CharTwo.AffineGroup
