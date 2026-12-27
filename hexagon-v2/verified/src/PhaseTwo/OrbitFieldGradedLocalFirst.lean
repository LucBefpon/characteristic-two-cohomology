import PhaseTwo.OrbitFieldGradedLocalGenerated

/-! # Descent of a specified comparison is tested on linear forms -/

namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.Symbol Multiplicity
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K L A B : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {m : Ideal A} {n : Ideal B}


open GaloisProjection

theorem ground_map (v : L ⊗[K] A →ₐ[L] L ⊗[K] B)
    (hv : ∀ x : A, ∃ y : B, v ((1:L) ⊗ₜ[K] x) = (1:L) ⊗ₜ[K] y) :
    ∃ u : A →ₐ[K] B, ∀ x, v ((1:L) ⊗ₜ[K] x) = (1:L) ⊗ₜ[K] u x := by
  let i := Scalar.Extends.original K L A
  let j := Scalar.Extends.original K L B
  change ∀ x, ∃ y, v (Scalar.incl K L A x) = Scalar.incl K L B y at hv
  choose f hf using hv
  refine ⟨{
    toFun := f
    map_zero' := j.injective (by rw [← hf,map_zero,map_zero,map_zero])
    map_one' := j.injective (by rw [← hf,map_one,map_one,map_one])
    map_add' x y := j.injective (by rw [← hf,map_add,map_add,map_add,hf,hf])
    map_mul' x y := j.injective (by rw [← hf,map_mul,map_mul,map_mul,hf,hf])
    commutes' c := j.injective (by rw [← hf,i.scalar,j.scalar,AlgHom.commutes])
  },hf⟩

variable {q : A →ₐ[K] K} {v : L ⊗[K] Tangent (RingHom.ker q) →ₐ[L] L ⊗[K] Tangent n}

def GroundFirst (v : L ⊗[K] Tangent m →ₐ[L] L ⊗[K] Tangent n) : Prop :=
  ∀ x ∈ piece K m 1, ∃ y, v ((1:L) ⊗ₜ[K] x) = (1:L) ⊗ₜ[K] y

theorem GroundFirst.map (h : GroundFirst v) :
    ∃ u : Tangent (RingHom.ker q) →ₐ[K] Tangent n,
      ∀ x, v ((1:L) ⊗ₜ[K] x) = (1:L) ⊗ₜ[K] u x := by
  let i : Tangent (RingHom.ker q) →ₐ[K] L ⊗[K] Tangent (RingHom.ker q) :=
    Algebra.TensorProduct.includeRight
  let j : Tangent n →ₐ[K] L ⊗[K] Tangent n := Algebra.TensorProduct.includeRight
  let P := j.range.comap ((v.restrictScalars K).comp i)
  have he : P = ⊤ := by
    apply generated q
    intro x hx
    obtain ⟨y,hy⟩ := h x hx
    exact ⟨y,hy.symm⟩
  apply ground_map
  intro x
  obtain ⟨y,hy⟩ := (show ((v.restrictScalars K).comp i) x ∈ j.range from
    (show x ∈ P by rw [he]; trivial))
  exact ⟨y,hy.symm⟩

theorem Comparison.ground (hv : Comparison v) (h : GroundFirst v) :
    ∃! u : Tangent (RingHom.ker q) →ₐ[K] Tangent n, Cone.Comparison u ∧
      Set.InjOn u (piece K (RingHom.ker q) 1 : Set _) ∧
      ∀ x, v ((1:L) ⊗ₜ[K] x) = (1:L) ⊗ₜ[K] u x := by
  obtain ⟨u,hu⟩ := h.map
  let i := Scalar.Extends.original K L (Tangent (RingHom.ker q))
  let j := Scalar.Extends.original K L (Tangent n)
  have := hv.reduced
  refine ⟨u,⟨⟨?_,?_,isReduced_of_injective _ j.injective,?_⟩,?_,hu⟩,?_⟩
  · intro r x hx
    apply (one_mem L _ _).mp
    rw [← hu]
    exact hv.maps ((one_mem L _ _).mpr hx)
  · intro y
    obtain ⟨x,hx⟩ := hv.onto ((1:L) ⊗ₜ[K] y)
    exact i.range_descend j u v hu hx
  · intro x hx
    apply i.injective
    rw [map_pow,map_zero]
    exact hv.kernel _ (by rw [Scalar.incl_apply,hu,hx,TensorProduct.tmul_zero])
  · intro x hx y hy he
    apply i.injective
    apply hv.linear ((one_mem L _ _).mpr hx) ((one_mem L _ _).mpr hy)
    rw [hu,hu,he]
  intro g hg
  exact AlgHom.ext fun x => j.injective ((hg.2.2 x).symm.trans (hu x))


theorem Comparison.realizes_iff (hv : Comparison v) (E : IntermediateField K L) :
    Realizes E v ↔ ∀ x ∈ piece K (RingHom.ker q) 1, Defined E (v ((1:L) ⊗ₜ[K] x)) := by
  constructor
  · rintro ⟨u,_,hu⟩ x _
    exact ⟨u ((1:E) ⊗ₜ[K] x),by rw [← hu,up_one]⟩
  intro h
  obtain ⟨u,hu⟩ := scope_top v E (generated q (scope v E) h)
  exact ⟨u,hv.descend hu,hu⟩

theorem Comparison.galois_iff [Normal K L] [Algebra.FiniteType K A]
    (hv : Comparison v) :
    (∃ E : IntermediateField K L, FiniteDimensional K E ∧ IsGalois K E ∧ Realizes E v) ↔
      ∀ x ∈ piece K (RingHom.ker q) 1,
        Defined (separableClosure K L) (v ((1:L) ⊗ₜ[K] x)) := by
  constructor
  · rintro ⟨E,_,hg,he⟩ x hx
    obtain ⟨T,hT,ht⟩ := ((hv.realizes_iff E).mp he x hx).coefficients
    apply ht
    intro c hc
    exact le_separableClosure K L E (hT c hc)
  intro h
  apply hv.galois_of_defined
  intro x
  change x ∈ scope v (separableClosure K L)
  rw [generated q (scope v _) h]
  trivial

end
end PhaseTwo.OrbitFieldGradedLocal
