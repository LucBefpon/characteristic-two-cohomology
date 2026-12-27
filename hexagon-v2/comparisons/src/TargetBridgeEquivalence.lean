import TargetBridgeComparison

/-! All sections of the atlas come from unique sections of the
localization sheaf. This includes empty opens and all restrictions. -/
namespace TargetBridge.Fractions
open TopologicalSpace PrimeSpectrum Char2Atlas
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {Y R : Type} [TopologicalSpace Y] [CommRing R] (p : Y → PrimeSpectrum R)
    (hp : Continuous p) (K Q : Type) [Field K] [Field Q] [Algebra K R] [Algebra K Q]
    [Algebra R Q] [IsScalarTower K R Q] [IsFractionRing R Q] {U V : Opens Y}

theorem toSec_inj (U : Opens Y) : Function.Injective (toSec p K Q U) := by
  intro s t e
  apply Subtype.ext
  funext x
  apply (atBase K Q (p x.val)).injective
  exact congrArg (germ (model p K Q) x) e

include hp in
theorem toSec_surj (U : Opens Y) : Function.Surjective (toSec p K Q U) := by
  intro s
  let f (x : U) := (atBase K Q (p x.val)).symm (germ (model p K Q) x s)
  have e (x : U) : (atBase K Q (p x.val) (f x) : Q) = s.val x :=
    congrArg Subtype.val ((atBase K Q (p x.val)).apply_symm_apply _)
  have hf : Regular p f := by
    intro x
    obtain ⟨V,hv,i,k⟩ := sec_locally s x
    obtain ⟨b,a,hb,eq⟩ := (Base.mem_iff K (p x.val) (s.val x)).mp (sec_mem s x)
    let D : Opens Y := ⟨p ⁻¹' (basicOpen b : Set _), (basicOpen b).isOpen.preimage hp⟩
    refine ⟨V ⊓ D, ⟨hv,hb⟩, inf_le_left.trans i, a, b, fun y => ⟨y.property.2, ?_⟩⟩
    let z : U := ⟨y.val, i y.property.1⟩
    apply (clear_iff K Q (p z.val) (f z) a b).mpr
    rw [e, k z y.property.1, eq]
  exact ⟨⟨f,hf⟩, sec_ext e⟩

def compare (U : Opens Y) : Sec p K U ≃ₐ[K] Char2Atlas.Sec (model p K Q) U :=
  AlgEquiv.ofBijective _ ⟨toSec_inj p K Q U, toSec_surj p hp K Q U⟩

theorem compare_natural (i : V ≤ U) (s : Sec p K U) :
    restrict i (compare p hp K Q U s) = compare p hp K Q V (res p K i s) := rfl

theorem compare_germ (s : Sec p K U) (x : U) :
    germ (model p K Q) x (compare p hp K Q U s) = atBase K Q (p x.val) (s.val x) := rfl

#print axioms compare
#print axioms compare_natural
#print axioms compare_germ

end
end TargetBridge.Fractions
