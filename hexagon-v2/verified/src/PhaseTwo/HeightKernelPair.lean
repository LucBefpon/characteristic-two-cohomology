import PhaseTwo.HeightKernelPieceExact

/-! # Rationality of the level and quotient maps over the ground field -/

namespace PhaseTwo.HeightKernel
noncomputable section
open CharTwo CharTwo.AffineGroup
open _root_.PhaseTwo.HeightField
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 540000
variable {K M N D : Type} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [AddCommGroup D] [Module K D]
    {P Q : Submodule K M} {P' Q' : Submodule K N}
variable {A : Type} [CommRing A] [Algebra K A] {L : AffineGroup K A}
    {V : L.Representation M} {W : L.Representation N}


/-- Rational structure on a nested pair, valid over arbitrary fields. -/
structure Pair (V : L.Representation M) (P Q : Submodule K M) where
  level : L.Representation Q
  layer : L.Representation (Piece P Q)
  inclusion : level.Intertwines V Q.subtype
  projection : level.Intertwines layer (project P Q)

theorem pair_exists (hp : V.CoeffStable P) (hq : V.CoeffStable Q) :
    Nonempty (Pair V P Q) := by
  obtain ⟨U,hu⟩ := V.induce Q.subtype Q.subtype_injective fun u x => by
    rw [Submodule.range_subtype]
    exact hq u x.val x.property
  have hl : U.CoeffStable (P.comap Q.subtype) := by
    intro u x hx
    rw [Submodule.mem_comap,← (Bar.FiniteGroup.intertwines_all _ _ _).mp hu]
    exact hp u _ hx
  obtain ⟨Z,hz⟩ := U.quotient_rep _ hl
  exact ⟨⟨U,Z,hu,hz⟩⟩

namespace Pair
variable (a : Pair V P Q) (b : Pair W P' Q')

theorem act_level (u : L.Dual) (x : Q) : (a.level.action u x).val = V.action u x.val :=
  ((Bar.FiniteGroup.intertwines_all _ _ _).mp a.inclusion u x).symm

theorem act_project (u : L.Dual) (x : Q) :
    a.layer.action u (project P Q x) = project P Q (a.level.action u x) :=
  (Bar.FiniteGroup.intertwines_all _ _ _).mp a.projection u x

theorem natural {f : M →ₗ[K] N} (hf : V.Intertwines W f)
    (hp : ∀ x ∈ P, f x ∈ P') (hq : ∀ x ∈ Q, f x ∈ Q') :
    a.layer.TestMap b.layer (pieceMap f hp hq) := by
  apply (Representation.intertwines_test _ _ _).mp
  apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
  intro u y
  obtain ⟨x,rfl⟩ := project_onto P Q y
  rw [pieceMap_project,b.act_project,a.act_project,pieceMap_project]
  apply congrArg (project P' Q')
  apply Subtype.ext
  rw [b.act_level]
  change W.action u (f x.val) = f (a.level.action u x).val
  rw [a.act_level]
  exact (Bar.FiniteGroup.intertwines_all _ _ _).mp hf u x.val

theorem natural_level {f : M →ₗ[K] N} (hf : V.Intertwines W f) (hq : ∀ x ∈ Q, f x ∈ Q') :
    a.level.TestMap b.level ((f.comp Q.subtype).codRestrict Q' fun x => hq x.val x.property) := by
  apply (Representation.intertwines_test _ _ _).mp
  apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
  intro u x
  apply Subtype.ext
  rw [b.act_level]
  change W.action u (f x.val) = f (a.level.action u x).val
  rw [a.act_level]
  exact (Bar.FiniteGroup.intertwines_all _ _ _).mp hf u x.val
end Pair


end
end PhaseTwo.HeightKernel
