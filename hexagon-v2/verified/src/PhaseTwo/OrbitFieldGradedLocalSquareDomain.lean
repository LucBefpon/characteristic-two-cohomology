import PhaseTwo.OrbitFieldGradedLocalSquares

/-! # Geometric integrality of the relative square algebra -/

namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.Symbol Multiplicity
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K L A B : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {m : Ideal A} {n : Ideal B}


variable [CharP K 2]

omit [CharP K 2] in
theorem square_image {C : Type} [CommRing C] [Algebra L C] {i : A →+* C}
    (h : Scalar.Extends K L i) {z : A} (hz : z ∈ squares K A) : i z ∈ squares L C := by
  change z ∈ Algebra.adjoin K _ at hz
  induction hz using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨b,rfl⟩ := ha
    change i (b^2) ∈ squares L C
    rw [map_pow]
    exact sq_mem L _
  | algebraMap k => rw [h.scalar]; exact (squares L C).algebraMap_mem _
  | add a b _ _ ha hb => rw [map_add]; exact (squares L C).add_mem ha hb
  | mul a b _ _ ha hb => rw [map_mul]; exact (squares L C).mul_mem ha hb

theorem square_zero_of_nil (h : GeometricSquares K A) {x : L ⊗[K] A}
    (hx : x ∈ squares L (L ⊗[K] A)) (hn : IsNilpotent x) : x = 0 := by
  let M := AlgebraicClosure L
  let := Algebra.compHom M (algebraMap K L)
  let := IsScalarTower.of_compHom K L M
  let := charP_of_injective_algebraMap (algebraMap K M).injective 2
  let := charP_of_injective_algebraMap (algebraMap K L).injective 2
  let w := up_extends (K := K) (E := L) (L := M) (A := A)
  obtain ⟨z,hz⟩ := squares_root (fun c : M => IsAlgClosed.exists_pow_nat_eq c (by decide))
    (square_image w hx)
  obtain ⟨n,he⟩ := hn.map (up K L M A)
  have hu : IsNilpotent z := ⟨2*n,by rw [pow_mul,hz,he]⟩
  apply w.injective
  rw [map_zero,← hz,h M z hu]

theorem squares_domain (h : GeometricSquares K A) (hp : (nilradical (L ⊗[K] A)).IsPrime) :
    IsDomain (squares L (L ⊗[K] A)) := by
  have : IsDomain (Reduced (L ⊗[K] A)) := Ideal.Quotient.isDomain _
  let i := (Ideal.Quotient.mkₐ L (nilradical (L ⊗[K] A))).comp (squares L (L ⊗[K] A)).val
  suffices Function.Injective i from this.isDomain i
  rw [injective_iff_map_eq_zero]
  intro x hx
  exact Subtype.ext (square_zero_of_nil h x.property
    (mem_nilradical.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)))

theorem squares_geometric (h : GeometricSquares K A)
    (hp : ∀ (M : Type) [Field M] [Algebra K M], (nilradical (M ⊗[K] A)).IsPrime) :
    GeometricDomain K (squares K A) := by
  intro M _ _
  have := squares_domain h (hp M)
  let e := (square_extends (K := K) (L := M) (A := A)).equiv
  exact e.injective.isDomain e

end
end PhaseTwo.OrbitFieldGradedLocal
