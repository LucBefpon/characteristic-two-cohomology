import FrobBridgeClosedMap

/-! Local lifts suffice both for uniqueness on a subspace and for
commutation with every intermediate restriction. -/
namespace FrobBridge
open CategoryTheory TopologicalSpace Char2Atlas
noncomputable section
set_option autoImplicit false

namespace Space
variable {X Y Z : Space} {f : X ⟶ Y} {g : Y ⟶ Z}
    {σ σ' : X.FromFrob} {ψ : Y.FromFrob} {τ : Z.FromFrob}

def LocalLift (f : X ⟶ Y) : Prop :=
  ∀ (U : Opens X.pts) (s : X.obj U) (x : U),
    ∃ (V : Opens Y.pts) (_ : f.pt x.val ∈ V) (i : preimage f.cont V ≤ U) (t : Y.obj V),
      X.res i s = f.app V t

theorem section_natural (σ : X.FromFrob) {U V : Opens X.pts} (i : V ≤ U) (s : X.obj U) :
    X.res i (sectionsOf σ U s) = sectionsOf σ V (X.res i s) := σ.natural i s

theorem Along.cancel (hg : LocalLift g) (h : Along (f ≫ g) σ τ) (k : Along g ψ τ) :
    Along f σ ψ := by
  apply (along_iff _ _ _).mpr
  intro U s
  apply Modules.local_ext X.structureModule (U := preimage f.cont U)
  intro x
  obtain ⟨V,hv,i,t,he⟩ := hg U s ⟨f.pt x.val,x.property⟩
  let j := preimage_le f.cont i
  refine ⟨preimage f.cont (preimage g.cont V),hv,j,?_⟩
  change X.res j (f.app U (sectionsOf ψ U s)) =
    X.res j (sectionsOf σ _ (f.app U s))
  rw [section_natural, f.natural i, f.natural i, section_natural, he, ← (along_iff _ _ _).mp k]
  exact (along_iff _ _ _).mp h V t

theorem Along.unique (hf : LocalLift f) (h : Along f σ ψ) (k : Along f σ' ψ) : σ = σ' := by
  have he := Along.cancel (f := 𝟙 X) (g := f) (σ := σ) (ψ := σ') hf h k
  exact Modules.ext fun U s => ((along_iff _ _ _).mp he U s).symm

#print axioms Along.cancel
#print axioms Along.unique

end Space

namespace Closed
open Space Char2Atlas.Reduced
variable {K E Y : Type} [Field K] [CharP K 2] [Field E] [Algebra K E] [TopologicalSpace Y]
    {L : Y → Subalgebra K E} [∀ y, IsLocalRing (L y)] {Z : Set Y}

theorem lifts (r : Representatives L) (hz : IsClosed Z) : LocalLift (embed r hz) := by
  intro A s x
  have hx : x.val.val ∈ ambient hz A := fun _ => x.property
  obtain ⟨U,hu,i,t,h⟩ := local_lift (show Sections L Z (ambient hz A) from s) hx
  have j : cut Z U ≤ A := fun y hy => i hy y.property
  refine ⟨U,hu,j,t,?_⟩
  apply (compare L hz U).injective
  exact h.trans (compare_quotient hz t).symm

#print axioms lifts

end Closed
end
end FrobBridge
