import PhaseTwo.ManuscriptEmbeddingChartExtent
import PhaseTwo.ManuscriptEmbeddingRational

/-!
# Regular functions and the translated action on the field of fractions
-/
namespace PhaseTwo.ManuscriptEmbedding.ChartModel
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

variable [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E] [IsDomain R]

omit [IsDomain R] in
theorem translate_one (x : E) : translate X E 1 x = x := by
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective R x
  rw [map_div₀,translate_base,translate_base,X.act_one,AlgHom.id_apply,AlgHom.id_apply]

omit [IsDomain R] in
theorem translate_mul (g h : G.Point K) (x : E) :
    translate X E (g*h) x = translate X E g (translate X E h x) := by
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective R x
  rw [map_div₀,map_div₀,map_div₀,translate_base,translate_base,translate_base,translate_base,
    translate_base,translate_base,X.act_mul]
  rfl

def ordinary (K R E : Type) [Field K] [CommRing R] [Algebra K R] [Field E]
    [Algebra K E] [Algebra R E] [IsScalarTower K R E] : Subalgebra K E :=
  (IsScalarTower.toAlgHom K R E).range

omit [IsDomain R] in
theorem ordinary_gauss [IsIntegrallyClosed R] [Algebra.FiniteType K R] :
    Gaussian (ordinary K R E).toSubmodule := by
  let U := ordinary K R E
  let e : R ≃ₐ[K] U := AlgEquiv.ofInjective (IsScalarTower.toAlgHom K R E)
    (IsFractionRing.injective R E)
  let : IsFractionRing U E := by
    apply IsFractionRing.of_field
    intro x
    obtain ⟨a,b,_,he⟩ := IsFractionRing.div_surjective R x
    exact ⟨e a,e b,he.symm⟩
  let : IsIntegrallyClosed U := IsIntegrallyClosed.of_equiv e.toRingEquiv
  let : Algebra.FiniteType K U := Algebra.FiniteType.of_surjective e.toAlgHom e.surjective
  let := Algebra.FiniteType.isNoetherianRing K U
  exact fun _ _ h => gauss (T := U) h

end
end PhaseTwo.ManuscriptEmbedding.ChartModel
