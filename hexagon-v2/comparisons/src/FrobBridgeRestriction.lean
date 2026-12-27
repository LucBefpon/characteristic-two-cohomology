import FrobBridgePull
import FrobBridgeDescend

/-! Passage to reduced subspaces respects every ambient map carrying
one closed subset into another, and preserves the splitting square. -/
namespace FrobBridge.Closed
open CategoryTheory TopologicalSpace Char2Atlas Char2Atlas.Reduced Space
noncomputable section
set_option autoImplicit false

variable {K E Q Y X : Type} [Field K] [Field E] [Algebra K E] [Field Q] [Algebra K Q]
    [TopologicalSpace Y] [TopologicalSpace X]
    {L : Y → Subalgebra K E} {M : X → Subalgebra K Q}
    [∀ y, IsLocalRing (L y)] [∀ x, IsLocalRing (M x)]
    {Z : Set Y} {W : Set X} {U V : Opens Y}
    (r : Representatives L) (s : Representatives M)
    (hz : IsClosed Z) (hw : IsClosed W)
    (f : RingedMap L M) (h : Set.MapsTo f.pt W Z)

def onPoints : W → Z := fun x => ⟨f.pt x.val,h x.property⟩

omit [∀ y, IsLocalRing (L y)] [∀ x, IsLocalRing (M x)] in
theorem onPoints_cont : Continuous (onPoints f h) :=
  (f.cont.comp continuous_subtype_val).subtype_mk _

def onSections (A : Opens Z) :
    Sections L Z (ambient hz A) →+*
      Sections M W (ambient hw (preimage (onPoints_cont f h) A)) :=
  (extend M hw (U := preimage f.cont (ambient hz A))
    (V := ambient hw (preimage (onPoints_cont f h) A))
    (fun _ hy k _ => hy k)).comp (pull r f h (ambient hz A))

theorem onSections_val (A : Opens Z) (t : Sections L Z (ambient hz A))
    (x : ambient hw (preimage (onPoints_cont f h) A)) (k : x.val ∈ W) :
    (onSections r hz hw f h A t).val x =
      fibrePull r f h x.val (t.val ⟨f.pt x.val,fun _ => x.property k⟩) :=
  extend_at hw (U := preimage f.cont (ambient hz A))
    (V := ambient hw (preimage (onPoints_cont f h) A))
    (fun _ hy k _ => hy k) (pull r f h (ambient hz A) t) x k

variable [CharP K 2]

def restriction : space s hw ⟶ space r hz where
  pt := onPoints f h
  cont := onPoints_cont f h
  app := onSections r hz hw f h
  natural := by
    intro A B i t
    apply ext_on hw
    intro x k
    exact (onSections_val r hz hw f h A t
      (Opens.inclusion (ambient_mono hw (preimage_le (onPoints_cont f h) i)) x) k).trans
      (onSections_val r hz hw f h B (res L Z (ambient_mono hz i) t) x k).symm
  localOnGerms := by
    intro A x hx t hu
    let u : ambient hw (preimage (onPoints_cont f h) A) := ⟨x.val,fun _ => hx⟩
    have he := onSections_val r hz hw f h A t u x.property
    change IsUnit ((onSections r hz hw f h A t).val u) at hu
    rw [he] at hu
    exact (fibrePull_local r f h x).map_nonunit _ hu

theorem restriction_square :
    restriction r s hz hw f h ≫ embed r hz = embed s hw ≫ forgetMap r s f := by
  apply hom_ext
  · rfl
  apply heq_of_eq
  change (fun U => (onSections r hz hw f h (cut Z U)).comp (quotient L hz U)) =
    (fun U => (quotient M hw (preimage f.cont U)).comp (f.app U).toRingHom)
  funext U
  apply RingHom.ext
  intro t
  apply ext_on hw
  intro x k
  have hx : f.pt x.val ∈ U := x.property k
  have he := onSections_val r hz hw f h (cut Z U) (quotient L hz U t) x k
  refine he.trans ?_
  exact (congrArg (fibrePull r f h x.val) (quotient_stalk hz (onPoints f h ⟨x.val,k⟩)
    hx t)).trans ((fibrePull_germ r f h x.val hx t).trans
      (quotient_stalk hw ⟨x.val,k⟩ hx (f.app U t)).symm)

theorem restriction_along {σ : (atlas M s).FromFrob} {ψ : (atlas L r).FromFrob}
    {τ : (space s hw).FromFrob} {υ : (space r hz).FromFrob}
    (hu : Along (embed r hz) υ ψ) (ht : Along (embed s hw) τ σ)
    (ha : Along (forgetMap r s f) σ ψ) :
    Along (restriction r s hz hw f h) τ υ := by
  apply Along.cancel (lifts r hz) _ hu
  rw [restriction_square]
  exact ht.comp ha

#print axioms restriction
#print axioms restriction_square
#print axioms restriction_along

end
end FrobBridge.Closed
