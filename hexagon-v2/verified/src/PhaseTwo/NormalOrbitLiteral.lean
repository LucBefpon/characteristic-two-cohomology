import PhaseTwo.NormalOrbitQuotient
import PhaseTwo.NormalOrbitFieldCompare
import PhaseTwo.NormalOrbitFull

/-! # Literal successive quotients and their universal exact sequences -/

noncomputable section
namespace PhaseTwo.NormalOrbit
open CharTwo CharTwo.AffineGroup HeightKernel
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K A M N : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {G : AffineGroup K A} {V : G.Representation M} {W : G.Representation N}
    {P Q : Submodule K M} {B : Submodule K N}
    (p : GaloisFiltration.Factor V W P Q B)

theorem quotient_apply (x : Q) : p.quotient ((P.comap Q.subtype).mkQ x) = p.map x := rfl

theorem literal :
    ∃ (U : G.Representation P) (Y : G.Representation Q)
        (Z : G.Representation (Q ⧸ (P.comap Q.subtype))) (T : G.Representation B),
      U.TestMap V P.subtype ∧ Y.TestMap V Q.subtype ∧ T.TestMap W B.subtype ∧
      UniversalExact U Y Z (Submodule.inclusion p.le) (P.comap Q.subtype).mkQ ∧
      Z.TestMap T p.quotient.toLinearMap := by
  obtain ⟨U,Y,T,hu,hy,ht,h⟩ := p.rational
  obtain ⟨Z,hz⟩ := T.induce p.quotient.toLinearMap p.quotient.injective fun _ _ =>
    ⟨_,p.quotient.apply_symm_apply _⟩
  refine ⟨U,Y,Z,T,hu,hy,ht,?_,(Representation.intertwines_test _ _ _).mp hz⟩
  apply universal_exact h.inclusion _ h.injective
  · rw [LinearMap.exact_iff,Submodule.range_inclusion,Submodule.ker_mkQ]
  · exact LinearMap.range_eq_top.mp (Submodule.range_mkQ _)
  have hp := (Bar.FiniteGroup.intertwines_all _ _ _).mp
    ((Representation.intertwines_test _ _ _).mpr h.projection)
  apply (Representation.intertwines_test _ _ _).mp
  apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
  intro θ x
  apply p.quotient.injective
  exact ((Bar.FiniteGroup.intertwines_all _ _ _).mp hz θ _).symm.trans (hp θ x)

end PhaseTwo.NormalOrbit
