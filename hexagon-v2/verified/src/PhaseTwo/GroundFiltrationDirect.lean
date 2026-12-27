import PhaseTwo.GroundFiltrationRational

/-! # Rational direct sums over the original field, including the summand inclusions -/

namespace PhaseTwo.GroundFiltration
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
variable {K A M L N : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {G : AffineGroup K A} [Field L] [Algebra K L]
    [IsAlgClosed L] [AddCommGroup N] [Module L N]
    {V : G.frobeniusTwist.Representation M} {Z : (G.extendField L).Representation N}
    {F : (G.extendField L).Flag} {d : F.Data}
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
open GroundSection HeightKernel
variable {P Q T : Submodule K M} {μ : F.P}
variable {m : ℤ} {c : F.P → ℕ} (s : Split d V m c)
namespace Split
open scoped Classical


theorem rational :
    ∃ (W : G.frobeniusTwist.Representation (Block d s.support c))
      (U : ∀ j : Index s.support c,
        G.frobeniusTwist.Representation (GroundSection.induced d j.1.val)),
      V.TestMap W s.e.toLinearMap ∧ W.TestMap V s.e.symm.toLinearMap ∧
      ∀ j, (U j).TestMap G.frobeniusTwist.leftRegular.rep (GroundSection.induced d j.1.val).subtype ∧
        W.TestMap (U j) (LinearMap.proj j) ∧
        (U j).TestMap W (LinearMap.single K
          (fun k : Index s.support c => ↥(GroundSection.induced d k.1.val)) j) := by
  obtain ⟨W,U,he,hi,h⟩ := s.representations
  refine ⟨W,U,he,hi,fun j => ⟨(h j).1,(h j).2,?_⟩⟩
  apply (Representation.intertwines_test _ _ _).mp
  apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
  intro u x
  funext k
  have hp := (Bar.FiniteGroup.intertwines_all _ _ _).mp
    ((Representation.intertwines_test _ _ _).mpr (h k).2) u (Pi.single j x)
  change (U k).action u ((Pi.single j x : Block d s.support c) k) = W.action u (Pi.single j x) k at hp
  change W.action u (Pi.single j x) k = (Pi.single j ((U j).action u x) : Block d s.support c) k
  rw [← hp]
  by_cases hk : k = j
  · subst k; rw [Pi.single_eq_same,Pi.single_eq_same]
  rw [Pi.single_eq_of_ne hk,Pi.single_eq_of_ne hk,map_zero]

end Split
end
end PhaseTwo.GroundFiltration
