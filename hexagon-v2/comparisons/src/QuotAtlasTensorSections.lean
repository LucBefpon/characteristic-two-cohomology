import QuotAtlasProductPull

/-!
The global functions of the product W × G. Point separation is used
only in the group variable of a tensor. The functions themselves are
still natural on all tests.
-/
namespace QuotAtlas
open CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 690000
local notation "tmap" => Algebra.TensorProduct.map

variable {K R A B : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {j : R →ₐ[K] A}
    {J : G.SubgroupEquations} {hc : Covers j (charts j)}

theorem specialize_tensor (i : R →ₐ[K] B) (g : G.Point K) (t : R ⊗[K] A) :
    specialize B g (tmap i (AlgHom.id K A) t) = i (specialize R g t) := by
  rw [specialize_apply,specialize_apply]
  exact Bar.FiniteGroup.slice_map _ i.toLinearMap _

theorem tensor_embedding (sep : G.separating) {i : R →ₐ[K] B} (hi : Function.Injective i) :
    Function.Injective (tmap i (AlgHom.id K A)) := by
  intro s t h
  apply sep.specialize_ext
  intro g
  apply hi
  rw [←specialize_tensor,←specialize_tensor,h]

theorem tensor_member (sep : G.separating) (hj : Function.Injective j) (t : A ⊗[K] A)
    (ht : ∀ g : G.Point K, specialize A g t ∈ j.range) :
    t ∈ (tmap j (AlgHom.id K A)).range := by
  obtain ⟨l,hl⟩ := j.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
  let z := TensorProduct.map l (LinearMap.id : A →ₗ[K] A) t
  refine ⟨z,sep.specialize_ext fun g => ?_⟩
  have h : specialize R g z = l (specialize A g t) := by
    rw [specialize_apply,specialize_apply]
    exact Bar.FiniteGroup.slice_map _ l _
  change specialize A g (tmap j (AlgHom.id K A) z) = _
  rw [specialize_tensor,h]
  obtain ⟨r,hr⟩ := ht g
  rw [←hr]
  exact congrArg j (DFunLike.congr_fun hl r)

theorem product_functions (sep : G.separating) (hj : Function.Injective j)
    (m : Homogeneous J (parameter G hc)) (hb : Function.Bijective (restrictGlobal K (charts j))) :
    Function.Bijective (restrictGlobal K (overGroup G (charts j))) := by
  constructor
  · intro x y h
    exact tensor_embedding sep hj (congrArg (evaluateTest (genericPair G hc)) h)
  intro f
  have h (g : G.Point K) : specialize A g (evaluateTest (genericPair G hc) f) ∈ j.range := by
    rw [generic_specialize]
    obtain ⟨r,hr⟩ := hb.surjective (onFunctions (prodSlice g (charts j)) f)
    rw [←hr]
    exact ⟨r,rfl⟩
  obtain ⟨r,hr⟩ := tensor_member sep hj _ h
  exact ⟨r,generic_detects m hr⟩

theorem product_domain [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] [IsDomain R]
    (red : G.Reductive) : IsDomain (R ⊗[K] A) := by
  let := Char2Atlas.productDomain red (FractionRing R)
  let i := IsScalarTower.toAlgHom K R (FractionRing R)
  have hi : Function.Injective i := IsFractionRing.injective R _
  exact Function.Injective.isDomain _ (tensor_embedding (G.separating_of_smooth red.smooth) hi)

#print axioms tensor_member
#print axioms product_functions
#print axioms product_domain

end
end QuotAtlas
