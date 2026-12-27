import PhaseTwo.OrbitFieldMarked
import PhaseTwo.RootLine

/-! Ground points and tangent vectors of the embedded Levi. -/
namespace PhaseTwo.OrbitFieldMarkedPair
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.Rigidity CharTwo.Extension.RootWeights CharTwo.Extension.FixedVector
open CharTwo.Extension.FixedVectorOrbit CharTwo.Extension.Integration
open HeightConjugate KernelField LineField OrbitField
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 960000
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] (red : G.Reductive) {F : (G.extendField L).Flag}
    {σ : (splitTorus K F.rank).Hom G}
    (hs : ∀ t, (σ.scalarExtension L).point (UpperField.parameter K t) = F.T.τ t)
variable {B : Type} [CommRing B] [Algebra L B] [Algebra.FiniteType L B]
    {H : AffineGroup L B} {P : H.Flag} {d : F.Data} {b : P.Data}
    {e : P.P ≃ₗ[ℤ] F.P} {ι : H.Hom (G.extendField L)}

def rational (ι : H.Hom (G.extendField L)) : Subgroup (H.Point L) :=
  (extendHom G L).range.comap ι.point

omit [CharP K 2] [CharP L 2] [Algebra.FiniteType K A] [Algebra.FiniteType L B]
    [IsAlgClosed L] in
theorem mem_rational {x : H.Point L} :
    x ∈ rational ι ↔ ∃ z : G.Point K, ι.point x = extendPoint L z :=
  ⟨fun ⟨z,hz⟩ => ⟨z,hz.symm⟩,fun ⟨z,hz⟩ => ⟨z,hz.symm⟩⟩

def vectors (ι : H.Hom (G.extendField L)) : AddSubgroup H.lie where
    carrier := {v | ∃ z : G.lie, ι.tangent v = KernelField.vector L z}
    zero_mem' := ⟨0,by simp [KernelField.vector]⟩
    add_mem' := by
      rintro x y ⟨v,hv⟩ ⟨w,hw⟩
      exact ⟨v + w,by rw [map_add,hv,hw];simp [KernelField.vector,TensorProduct.tmul_add]⟩
    neg_mem' := by
      rintro x ⟨v,hv⟩
      exact ⟨-v,by simp [hv,KernelField.vector,TensorProduct.tmul_neg]⟩

omit [CharP L 2] [Algebra.FiniteType L B] [IsAlgClosed L] in
theorem mem_vectors {x : H.lie} :
    x ∈ vectors ι ↔ ∃ z : G.lie, ι.tangent x = KernelField.vector L z := Iff.rfl

omit [CharP L 2] [Algebra.FiniteType L B] [IsAlgClosed L] in
theorem mul_vector {x : H.lie} (hx : x ∈ vectors ι) (t : K) :
    (algebraMap K L t) • x ∈ vectors ι := by
  obtain ⟨v,hv⟩ := mem_vectors.mp hx
  refine mem_vectors.mpr ⟨t • v,?_⟩
  rw [map_smul,hv]
  apply KernelField.vector_ext L
  intro y
  change algebraMap K L t * (KernelField.vector L v).val.lin ((1 : L) ⊗ₜ[K] y) =
    (KernelField.vector L (t • v)).val.lin ((1 : L) ⊗ₜ[K] y)
  rw [KernelField.vector_eval,KernelField.vector_eval,← map_mul]
  rfl

omit [IsAlgClosed L] in
theorem bracket {x y : H.lie} (hx : x ∈ vectors ι) (hy : y ∈ vectors ι) :
    H.model.ad x y ∈ vectors ι := by
  obtain ⟨v,hv⟩ := mem_vectors.mp hx
  obtain ⟨w,hw⟩ := mem_vectors.mp hy
  exact mem_vectors.mpr ⟨_, by rw [Rep.tangent_bracket,hv,hw];exact vector_ad L v w⟩

omit [CharP L 2] [Algebra.FiniteType L B] [IsAlgClosed L] in
theorem conjugate {x : H.lie} {g : H.Point L} (hg : g ∈ rational ι) (hx : x ∈ vectors ι) :
    localAd g x ∈ vectors ι := by
  obtain ⟨v,hv⟩ := mem_vectors.mp hx
  obtain ⟨z,hz⟩ := mem_rational.mp hg
  exact mem_vectors.mpr ⟨_, by rw [Hom.adjoint_map,hz,hv];exact vector_Ad L z v⟩

end
end PhaseTwo.OrbitFieldMarkedPair
