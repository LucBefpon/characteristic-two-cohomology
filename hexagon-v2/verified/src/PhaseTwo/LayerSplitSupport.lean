import PhaseTwo.LayerSplitLabel
import PhaseTwo.LayerSplitMap

/-! # Intrinsic highest-label support over the original field -/

namespace PhaseTwo.LayerSplit
noncomputable section
open CharTwo CharTwo.AffineGroup HeightKernel HeightField GroundSequence Isotypic
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 620000
open GroundFiltration
variable {K E A B M N L : Type} [Field K] [Field E] [CharP E 2] [Algebra K E]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra E B]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {H : AffineGroup K A} {G : AffineGroup E B}
    {j : G.frobeniusTwist.Isomorphism (H.extendField E)}
    [Field L] [Algebra E L] [IsAlgClosed L] {F : (G.extendField L).Flag}
    {d : F.Data} {σ : (splitTorus E F.rank).Hom G.frobeniusTwist}
    {V : H.Representation M} {W : H.Representation N} {m : ℤ}

/-- A split presentation of a ground representation at a single height.
Its labels may have arbitrary finite multiplicities. -/
structure Presentation (j : G.frobeniusTwist.Isomorphism (H.extendField E))
    (d : F.Data) (V : H.Representation M) (m : ℤ) where
  U : Type
  [add : AddCommGroup U]
  [mod : Module E U]
  X : G.frobeniusTwist.Representation U
  c : F.P → ℕ
  split : Split d X m c
  change : Change j V X

attribute [instance] Presentation.add Presentation.mod

namespace Presentation
variable (p : Presentation j d V m) (q : Presentation j d W m)

def atWeights (S : Set F.P) : Submodule K M :=
  (((supported p.split S).comap p.change.e.toLinearMap).restrictScalars K).comap
    (TensorProduct.mk K E M 1)

theorem mem (S : Set F.P) (x : M) :
    x ∈ p.atWeights S ↔ p.change.e ((1:E) ⊗ₜ[K] x) ∈ supported p.split S := Iff.rfl

theorem stable (S : Set F.P) : V.CoeffStable (p.atWeights S) := by
  intro u x hx
  rw [p.mem,← p.change.lifts]
  exact supported_stable _ _ _ _ ((p.mem _ _).mp hx)

variable [Algebra.FiniteType E B] [CharP L 2] (red : G.Reductive) (hs : UpperField.Matches F σ)
include red hs

theorem natural {T : M →ₗ[K] N} (ht : V.TestMap W T) (S : Set F.P) :
    (p.atWeights S).map T ≤ q.atWeights S := by
  rintro _ ⟨x,hx,rfl⟩
  rw [q.mem,← LinearMap.baseChange_tmul,← transport_apply p.change q.change]
  exact map_supported p.split q.split red hs (transport_test _ _ ht) S
    ⟨_,(p.mem _ _).mp hx,rfl⟩

theorem independent (p' : Presentation j d V m) (S : Set F.P) :
    p.atWeights S = p'.atWeights S := by
  have hid : V.TestMap V LinearMap.id := (Representation.intertwines_test _ _ _).mp
    ((Bar.FiniteGroup.intertwines_all _ _ _).mpr fun _ _ => rfl)
  exact le_antisymm (fun x hx => p.natural p' red hs hid S ⟨x,hx,rfl⟩)
    (fun x hx => p'.natural p red hs hid S ⟨x,hx,rfl⟩)
end Presentation
end
end PhaseTwo.LayerSplit
