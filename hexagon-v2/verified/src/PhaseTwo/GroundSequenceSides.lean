import PhaseTwo.GroundSequenceStep

/-! # The same proper step occurs in the source and one of its two subquotients -/

namespace PhaseTwo.GroundSequence
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
variable {K A M L N : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {G : AffineGroup K A} [Field L] [Algebra K L]
    [Infinite L] [AddCommGroup N] [Module L N]
    {V : G.frobeniusTwist.Representation M} {Z : (G.extendField L).Representation N}
    {F : (G.extendField L).Flag} {d : F.Data}
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
open GroundFiltration HeightKernel GroundSection
variable {P Q T S : Submodule K M} {μ : F.P} {D : Type} [AddCommGroup D] [Module K D]
    {W : G.frobeniusTwist.Representation D} {f : M →ₗ[K] D} {P' Q' : Submodule K D}


namespace Step
variable (h : Step d V W f P Q)
include h

theorem left (hf : V.Intertwines W f) :
    Link d V (LinearMap.ker f ⊓ P) (LinearMap.ker f ⊓ Q) := by
  refine ⟨inf_le_inf_left _ h.1,?_,?_⟩
  · intro u x hx
    refine ⟨LinearMap.mem_ker.mpr ?_,h.2.1 u _ hx.2⟩
    rw [← (Bar.FiniteGroup.intertwines_all _ _ _).mp hf,LinearMap.mem_ker.mp hx.1,map_zero]
  rcases h.2.2 with rfl | ⟨μ,_,⟨_,a⟩|⟨e,_⟩⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨μ,a⟩
  exact Or.inl e

theorem right (hf : V.Intertwines W f) : Link d W (P.map f) (Q.map f) := by
  refine ⟨Submodule.map_mono h.1,?_,?_⟩
  · rintro u _ ⟨x,hx,rfl⟩
    exact ⟨_,h.2.1 u _ hx,((Bar.FiniteGroup.intertwines_all _ _ _).mp hf u x).symm⟩
  rcases h.2.2 with rfl | ⟨μ,_,⟨e,_⟩|⟨_,a⟩⟩
  · exact Or.inl rfl
  · exact Or.inl e
  exact Or.inr ⟨μ,a⟩

theorem source : Link d V P Q :=
  ⟨h.1,h.2.1,h.2.2.imp id (fun ⟨μ,hμ,_⟩ => ⟨μ,hμ⟩)⟩

theorem exact (hf : V.Intertwines W f) (hp : V.CoeffStable P) :
    Nonempty (ExactLayers V W (show P.map f = P.map f from rfl)
      (show Q.map f = Q.map f from rfl)) :=
  exact_layers _ _ h.1 hf hp h.2.1

end Step
end
end PhaseTwo.GroundSequence
