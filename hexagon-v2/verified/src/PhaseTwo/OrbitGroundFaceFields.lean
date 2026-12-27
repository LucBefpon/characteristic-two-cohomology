import PhaseTwo.OrbitGroundFaceEntries

/-! # The commutant is the product of the stabilizer fields on the surviving orbits -/

namespace PhaseTwo.OrbitGroundFace
noncomputable section
open CharTwo GaloisAction GaloisBlock
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 520000
variable {K E R S I : Type} [Field K] [Field E] [Algebra K E]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {s : System K E R I} {f : R →ₐ[K] S} {P : Set I}
open CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction WeightBlock
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S}
    {U : ℤ → Submodule K R} {V : ℤ → Submodule K S}
variable {D : ℕ → Submodule K R} {F : ℕ → Submodule K S}
    (b : Retraction X Y U V D F f)
variable [FiniteDimensional K E] [IsGalois K E]
    (hc : s.Commutant (endomorphisms X U))
    (sel : ∀ x, b.lift (f x) = s.select (active s P) x)


namespace Retraction

theorem entries_inj : Function.Injective (b.entries hc sel) := by
  intro T W e
  apply Subtype.ext
  apply b.up_inj
  apply s.projection_test
  intro a
  by_cases ha : a ∈ active s P
  · exact (s.fieldEquiv_eq_iff hc a (b.upMember T) (b.upMember W)).mp
      (congrFun e ⟨a,ha⟩)
  apply LinearMap.ext
  intro x
  have he : f (s.projection a x) = 0 := by
    apply b.lift_injective
    rw [sel,map_zero]
    have hp := LinearMap.congr_fun (s.select_projection (active s P) a) x
    rwa [ite_eq_right ha] at hp
  rw [LinearMap.comp_apply,LinearMap.comp_apply,up_apply,up_apply,he,map_zero,map_zero,map_zero,map_zero]

theorem entries_down (c : Canonical X U D) (T : endomorphisms X U) (a : active s P) :
    b.entries hc sel (b.downMember T) a = s.fieldEquiv hc T a.val := by
  rw [entries_apply,s.fieldEquiv_eq_iff]
  apply LinearMap.ext
  intro x
  change b.upEnd (b.downEnd T.val) (s.projection a.val x) = T.val (s.projection a.val x)
  rw [b.up_down c T.property]
  exact congrArg T.val (b.lift_selected sel a x)

def fieldEquiv (c : Canonical X U D) (hc : s.Commutant (endomorphisms X U))
    (sel : ∀ x, b.lift (f x) = s.select (active s P) x) :
    endomorphisms Y V ≃ₐ[K] (∀ a : active s P, s.field (s.choose a.val)) :=
  AlgEquiv.ofBijective (b.entries hc sel) ⟨b.entries_inj hc sel,by
    classical
    intro z
    let u (a : s.Index) : s.field (s.choose a) := if ha : a ∈ active s P then z ⟨a,ha⟩ else 0
    refine ⟨b.downMember ((s.fieldEquiv hc).symm u),?_⟩
    funext a
    rw [b.entries_down hc sel c,(s.fieldEquiv hc).apply_symm_apply]
    exact dite_eq_left a.property⟩

theorem fieldEquiv_down (c : Canonical X U D) (T : endomorphisms X U) (a : active s P) :
    b.fieldEquiv c hc sel (b.downMember T) a = s.fieldEquiv hc T a.val :=
  b.entries_down hc sel c T a

end Retraction

end
end PhaseTwo.OrbitGroundFace
