import EveAffineGlobal
import EveAffineStalk
import EveAffineCriterion

/-!
The concrete tensor open is a product even for arbitrary LRS sources.
Compare it with a possibly weaker Binary witness for the same factors.
-/
namespace TargetBridge.OpenProduct
open TopologicalSpace PrimeSpectrum LRS CharTwo CharTwo.OrbitOpen QuotAtlas Algebra.TensorProduct
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {K Z D R A : Type} [Field K] [TopologicalSpace Z] [TopologicalSpace D]
    [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    {L : LRS K Z} {M : LRS K D} (G : AffineGroup K A) (U : Set R)

/-- The two released projections have the unrestricted LRS universal
property. The tensor map lands in the open by its first projection. -/
theorem universal (l : Hom L (openSpec K (zariski U))) (r : Hom L (Spec K A)) :
    ∃! t : Hom L (openSpec K (zariski (overGroup G U))),
      (fst G U).comp t = l ∧ (snd G U).comp t = r := by
  let s := openSpec.sub K (zariski U)
  let d := openSpec.sub K (zariski (overGroup G U))
  let left := Spec.map (includeLeft : R →ₐ[K] R ⊗[K] A)
  let right := Spec.map (includeRight : A →ₐ[K] R ⊗[K] A)
  have sq : s.comp (fst G U) = left.comp d := openMap_sub _ (left_mem G U)
  obtain ⟨v,⟨hl,hr⟩,hv⟩ := Spec.tensor_universal (s.comp l) r
  have lands (z : Z) : v.pt z ∈ zariski (overGroup G U) := by
    have e : left.comp v = s.comp l := hl
    have m : (left.comp v).pt z ∈ zariski U := by
      rw [e]
      exact (l.pt z).property
    obtain ⟨x,hx,hn⟩ := (mem_zariski _).mp m
    exact (mem_zariski _).mpr ⟨_,⟨x,hx,rfl⟩,hn⟩
  obtain ⟨t,ht,unique⟩ := openSpec.lift_unique v lands
  refine ⟨t,⟨?_,?_⟩,?_⟩
  · apply (openSpec.sub_open K (zariski U)).mono
    exact (congrArg (fun w => Hom.comp w t) sq).trans
      ((congrArg (Hom.comp left) ht).trans hl)
  · exact (congrArg (Hom.comp right) ht).trans hr
  rintro k ⟨kl,kr⟩
  apply unique
  apply hv
  exact ⟨(congrArg (fun w => Hom.comp w k) sq.symm).trans (congrArg (Hom.comp s) kl),kr⟩

variable {U} (b : Binary (openSpec K (zariski U)) (Spec K A) M)

/-- The comparison for the identity is a section of the canonical map
from the given Binary witness to the concrete tensor open. Its reverse
composite acts as the identity on all maps from charted sources. -/
theorem comparison_retract :
    let W := openSpec K (zariski U)
    let T := openSpec K (zariski (overGroup G U))
    let k := comparison G b (Hom.ident W)
    ∃ r : Hom M T, (fst G U).comp r = b.fst ∧ (snd G U).comp r = b.snd ∧
      r.comp k = Hom.ident T ∧
      ∀ {E : Type} [TopologicalSpace E] {N : LRS K E}, HasCharts N →
        ∀ t : Hom N M, k.comp (r.comp t) = t := by
  intro W T k
  obtain ⟨r,⟨rl,rr⟩,_⟩ := universal G U b.fst b.snd
  have kl : b.fst.comp k = fst G U := (comparison_spec G b (Hom.ident W)).1
  have kr : b.snd.comp k = snd G U := (comparison_spec G b (Hom.ident W)).2
  refine ⟨r,rl,rr,?_,?_⟩
  · apply (product G U).ext_of_charts (openSpec.hasCharts K _)
    · exact (congrArg (fun w => Hom.comp w k) rl).trans kl
    · exact (congrArg (fun w => Hom.comp w k) rr).trans kr
  intro E _ N hN t
  apply b.ext_of_charts hN
  · exact (congrArg (fun w => Hom.comp w (r.comp t)) kl).trans
      (congrArg (fun w => Hom.comp w t) rl)
  · exact (congrArg (fun w => Hom.comp w (r.comp t)) kr).trans
      (congrArg (fun w => Hom.comp w t) rr)

/-- With a charted ambient product the comparison is an isomorphism of
the actual locally ringed spaces, still with the given projections. -/
theorem comparison_iso (hM : HasCharts M) :
    let W := openSpec K (zariski U)
    let T := openSpec K (zariski (overGroup G U))
    let k := comparison G b (Hom.ident W)
    ∃ r : Hom M T, (fst G U).comp r = b.fst ∧ (snd G U).comp r = b.snd ∧
      r.comp k = Hom.ident T ∧ k.comp r = Hom.ident M := by
  obtain ⟨r,rl,rr,hk,h⟩ := comparison_retract G b
  exact ⟨r,rl,rr,hk,h hM (Hom.ident M)⟩

#print axioms universal
#print axioms comparison_retract
#print axioms comparison_iso

end
end TargetBridge.OpenProduct

-- The client-facing types in the combined import.
#check @TargetBridge.openSpec.fromAffines
#check @TargetBridge.OpenProduct.fromPairs
#check @TargetBridge.OpenProduct.comparison_spec
#check @TargetBridge.OpenProduct.target_test_iff
#check @TargetBridge.Equivariant.tests_iff
#check @TargetBridge.OpenProduct.universal
#print axioms TargetBridge.OpenProduct.target_test_iff
#print axioms TargetBridge.OpenProduct.fromPairs
