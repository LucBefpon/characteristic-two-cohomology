import FrobBridgeFactor
import FrobBridgeCoherence

/-! Uniqueness of the reduced subspace over an atlas. The two locally
ringed spaces are identified via their local quotient maps, without
assuming a global lift of sections or identifying stalk types by fiat. -/
namespace FrobBridge
open CategoryTheory TopologicalSpace Char2Atlas Space
noncomputable section
set_option autoImplicit false

namespace Space
variable {X Y Z : Space} {f : X ⟶ Z} {g : Y ⟶ Z}

theorem over_iso (a : Over f g) (b : Over g f)
    (hf : Function.Injective f.pt) (hg : Function.Injective g.pt) :
    ∃! e : X ≅ Y, e.hom ≫ g = f := by
  let := b.lifts.mono hf
  let := a.lifts.mono hg
  have h₁ : a.hom ≫ b.hom = 𝟙 X := by
    apply (cancel_mono f).mp
    rw [Category.assoc,b.triangle,a.triangle,Category.id_comp]
  have h₂ : b.hom ≫ a.hom = 𝟙 Y := by
    apply (cancel_mono g).mp
    rw [Category.assoc,a.triangle,b.triangle,Category.id_comp]
  exact ⟨⟨a.hom,b.hom,h₁,h₂⟩,a.triangle,fun _ he =>
    Iso.ext ((cancel_mono g).mp (he.trans a.triangle.symm))⟩

theorem stable_of_kernel {W : Set Z.pts} {σ : X.FromFrob} {τ : Z.FromFrob}
    (h : Along f σ τ) (hk : ∀ U, RingHom.ker (f.app U) = Z.ideal W U) :
    Stable τ W := by
  intro U s hs
  rw [←hk,RingHom.mem_ker] at hs ⊢
  rw [(along_iff _ _ _).mp h,hs,map_zero]

end Space

namespace Closed
variable {K E Y : Type} [Field K] [CharP K 2] [Field E] [Algebra K E] [TopologicalSpace Y]
    {L : Y → Subalgebra K E} [∀ y, IsLocalRing (L y)] (r : Representatives L)
    {X : Space} {f : X ⟶ atlas L r} {Z : Set Y} (hz : IsClosed Z)

theorem identify (hf : Topology.IsEmbedding f.pt) (hl : LocalLift f)
    (he : Set.range f.pt = Z) (hk : ∀ U, RingHom.ker (f.app U) = (atlas L r).ideal Z U) :
    ∃! e : X ≅ space r hz, e.hom ≫ embed r hz = f := by
  subst Z
  let u := hf.toHomeomorph
  have eq (U : Opens (atlas L r).pts) : RingHom.ker (f.app U) = RingHom.ker ((embed r hz).app U) :=
    (hk U).trans (kernel r hz U).symm
  let a : Over f (embed r hz) := {
    pt := u
    cont := u.continuous
    comm := fun _ => rfl
    lifts := lifts r hz
    kernel := fun U => (eq U).ge }
  let b : Over (embed r hz) f := {
    pt := u.symm
    cont := u.symm.continuous
    comm := fun x => congrArg Subtype.val (u.apply_symm_apply x)
    lifts := hl
    kernel := fun U => (eq U).le }
  exact over_iso a b hf.injective Subtype.val_injective

theorem identify_along (hf : Topology.IsEmbedding f.pt) (hl : LocalLift f)
    (he : Set.range f.pt = Z) (hk : ∀ U, RingHom.ker (f.app U) = (atlas L r).ideal Z U)
    {σ : X.FromFrob} {τ : Operator L 1} (ha : Along f σ (operatorEquiv r τ)) :
    ∃ k : Preserves τ Z, ∃! e : X ≅ space r hz,
      e.hom ≫ embed r hz = f ∧ Along e.hom σ (induced r hz k) := by
  have k := (atlas_stable r τ Z).mp (stable_of_kernel ha hk)
  obtain ⟨e,ht,hu⟩ := identify r hz hf hl he hk
  refine ⟨k,e,⟨ht,?_⟩,fun v hv => hu v hv.1⟩
  apply Along.cancel (lifts r hz) _ (induced_along r hz k)
  rw [ht]
  exact ha

#print axioms Space.over_iso
#print axioms Space.stable_of_kernel
#print axioms identify
#print axioms identify_along

end Closed
end
end FrobBridge
