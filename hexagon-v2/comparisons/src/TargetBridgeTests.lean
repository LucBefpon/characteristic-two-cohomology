import TargetBridgeRead
import TargetBridgeSubspace
import TargetBridgeProduct
import QuotAtlasFractions

/-! Compare the quotient's actual affine-test functor with maps from
affine locally ringed spaces, naturally over every K-algebra. -/
namespace TargetBridge
open TopologicalSpace PrimeSpectrum LRS CharTwo.OrbitOpen QuotAtlas
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 680000

variable {K R B S T : Type} [Field K] [CommRing R] [Algebra K R] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T] {U : Set R} {V : Set B}

def asMap (p : Test K U S) : Hom (Spec K S) (openSpec K (zariski U)) :=
  openSpec.factor (Spec.map p.val) ((covers_iff p.val U).mp p.property)

theorem asMap_pt (p : Test K U S) (q : PrimeSpectrum S) :
    ((asMap p).pt q).val = comap p.val.toRingHom q := rfl

theorem asMap_sub (p : Test K U S) :
    (openSpec.sub K (zariski U)).comp (asMap p) = Spec.map p.val :=
  openSpec.sub_factor _ _

theorem asMap_bijective : Function.Bijective (asMap (K := K) (U := U) (S := S)) := by
  constructor
  · intro p q e
    apply Subtype.ext
    apply Spec.map_bijective.1
    rw [←asMap_sub,←asMap_sub,e]
  · intro f
    obtain ⟨u,e⟩ := Spec.map_bijective.2 ((openSpec.sub K (zariski U)).comp f)
    have hu : Covers u U := by
      apply (covers_iff u U).mpr
      intro q
      change (Spec.map u).pt q ∈ zariski U
      rw [e]
      exact (f.pt q).property
    exact ⟨⟨u,hu⟩,(openSpec.sub_open K (zariski U)).mono ((asMap_sub _).trans e)⟩

theorem asMap_push (p : Test K U S) (u : S →ₐ[K] T) :
    (asMap p).comp (Spec.map u) = asMap (push u p) := by
  apply (openSpec.sub_open K (zariski U)).mono
  exact (congrArg (fun t => Hom.comp t (Spec.map u)) (asMap_sub p)).trans
    (((Spec.chart K R).map_comp p.val u).trans (asMap_sub (push u p)).symm)

/-- Restrict an affine map along the given inclusion of opens. -/
def openMap (u : R →ₐ[K] B) (m : ∀ q : zariski V, comap u.toRingHom q.val ∈ zariski U) :
    Hom (openSpec K (zariski V)) (openSpec K (zariski U)) :=
  openSpec.factor ((Spec.map u).comp (openSpec.sub K _)) m

theorem openMap_sub (u : R →ₐ[K] B)
    (m : ∀ q : zariski V, comap u.toRingHom q.val ∈ zariski U) :
    (openSpec.sub K _).comp (openMap u m) = (Spec.map u).comp (openSpec.sub K _) :=
  openSpec.sub_factor _ _

theorem openMap_test (u : R →ₐ[K] B)
    (m : ∀ q : zariski V, comap u.toRingHom q.val ∈ zariski U)
    (p : Test K V S) (q : Test K U S) (e : p.val.comp u = q.val) :
    (openMap u m).comp (asMap p) = asMap q := by
  apply (openSpec.sub_open K (zariski U)).mono
  refine (congrArg (fun t => Hom.comp t (asMap p)) (openMap_sub u m)).trans ?_
  refine (congrArg (Hom.comp (Spec.map u)) (asMap_sub p)).trans ?_
  exact ((Spec.chart K R).map_comp u p.val).trans
    ((congrArg Spec.map e).trans (asMap_sub q).symm)

#print axioms asMap_bijective
#print axioms asMap_push
#print axioms openMap_test

end
end TargetBridge
