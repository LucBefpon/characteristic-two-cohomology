import CharTwo.VertexDualityCover

/-!
# The generator shift and cohomological codimension

For an ambient polynomial ring with total weight s and a normalization
of dimension D, the unshifted Ext class has degree D − s. Twisting the
target by the top form of degree s gives exactly the class of degree D.
-/
namespace CharTwo.Canonical.Ambient
noncomputable section
open MvPolynomial
set_option autoImplicit false
variable {K R ι : Type} [Field K] [CommRing R] [Algebra K R]
    {σ B : Type} {d : ℕ} {w : B → ℕ} {r : σ → R} {g : B → R}
    {W : IndexedAlgebra K R ℤ}
    [Fintype σ] (N : Internal W)
    (F : Vertex.Free.Presentation K (fun j a => a ∈ W.space j) d w r g)
    [Fintype ι] [Fintype B] [Algebra (PolyRing K σ ι) R]
    {x : ι → R} {e : ι → ℕ}
    (hR : ∀ p, algebraMap (PolyRing K σ ι) R p = present K r x p)
    (hx : ∀ i, x i ∈ W.space (e i))

def total (σ : Type) [Fintype σ] (d : ℕ) (e : ι → ℕ) : ℕ :=
  d * Fintype.card σ + ∑ i, e i

omit [Fintype B] [Algebra (PolyRing K σ ι) R] in
theorem codimension (σ : Type) [Fintype σ] :
    Fintype.card (ι ⊕ σ) - Fintype.card σ = Fintype.card ι := by
  rw [Fintype.card_sum,Nat.add_sub_cancel]

omit [Fintype B] [Fintype ι] [Fintype σ] in
include hR in
theorem tower : IsScalarTower K (PolyRing K σ ι) R :=
  IsScalarTower.of_algebraMap_eq fun c => by rw [hR,AlgHom.commutes]

omit [Fintype B] [Fintype ι] in
include F hR hx in
theorem over : Over (polynomials K σ d e) W := by
  intro j p hp
  rw [hR]
  exact present_graded F.parameter hx hp

variable [CharP K 2] [IsDomain R] {b : B} {τ : B ≃ B} (ht : ∀ j, w j + w (τ j) = w b)

include N F hR hx ht in
theorem regular_generator :
    Nonempty (Generator (polynomials K σ d e) W (Fintype.card ι)
      (-(w b : ℤ) - ∑ i, (e i : ℤ))) := by
  let := (change K ι r).toRingHom.toAlgebra
  have hT : ∀ p, algebraMap (PolyRing K σ ι) (MvPolynomial ι R) p = change K ι r p := fun _ => rfl
  have : IsScalarTower K (PolyRing K σ ι) (MvPolynomial ι R) :=
    IsScalarTower.of_algebraMap_eq fun c => ((change K ι r).commutes c).symm
  let π : MvPolynomial ι R →ₐ[PolyRing K σ ι] R :=
    { toRingHom := (aeval x).toRingHom
      commutes' := fun p => (hR p).symm }
  have hπ : ∀ i t, t ∈ (weighted W e).space i → π t ∈ W.space i :=
    fun _ _ h => graded_aeval W e h hx
  have hQ : QuotientBy (relation x) Finset.univ π := by
    refine ⟨fun a => ⟨C a,?_⟩,relation_kernel x⟩
    change aeval x (C a) = a
    rw [aeval_C]
    rfl
  obtain ⟨u,hu⟩ := dual_elements N F ht
  have hL : Over (polynomials K σ d e) (weighted W e) :=
    fun h => change_graded F.parameter h
  exact Trace.generator (polyInternal K σ d e) (weightedInternal N e) N hL hπ hQ
    (cover F hT b u hu) (weighted_relation W e hx) (relation_regular x) (traceMap_pure N F hT b e)

include N F hR hx ht in
theorem ambient_generator (he : w b = (d-1) * Fintype.card σ) :
    Nonempty (Generator (polynomials K σ d e) W (Fintype.card (ι ⊕ σ) - Fintype.card σ)
      ((Fintype.card σ : ℤ) - total σ d e)) := by
  rw [codimension]
  have h := regular_generator N F hR hx ht
  rw [he,Nat.cast_mul,Nat.cast_sub F.pos,Nat.cast_one,sub_mul,one_mul] at h
  rw [total,Nat.cast_add,Nat.cast_mul,Nat.cast_sum]
  convert h using 2
  omega

end
end CharTwo.Canonical.Ambient
