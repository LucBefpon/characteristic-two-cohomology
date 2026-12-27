import PhaseTwo.EtaleNeighborhoodProducts
import PhaseTwo.EtaleNeighborhoodConverse
import PhaseTwo.EtaleNeighborhoodPullback
import PhaseTwo.EtaleNeighborhoodImmersion
import PhaseTwo.C

/-! # Theorem C with faithfully flat étale covers of marked neighbourhoods -/

namespace PhaseTwo.EtaleNeighborhood
noncomputable section
open CharTwo CharTwo.OrbitOpen
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000


open PhaseTwo.Etale PhaseTwo.Chart PrimeSpectrum Algebra.TensorProduct
variable {K R S T : Type} [Field K] [CommRing R] [CommRing S] [CommRing T]
    [Algebra K R] [Algebra K S] [Algebra K T] {f : R →ₐ[K] S} {u : S →ₐ[K] K}


/-- The original marked arrow can be taken to be a Zariski open quotient
map on spectra, with an open and closed diagonal and an étale cover after
every affine base change. -/
theorem geometry [IsAlgClosed K] [Algebra.FiniteType K R] [Algebra.FiniteType K S]
    (hc : Certificate f) (hf : Fppf f.toRingHom) :
    IsOpenMap (comap f.toRingHom) ∧ Topology.IsQuotientMap (comap f.toRingHom) ∧
    (letI := f.toRingHom.toAlgebra
     Topology.IsOpenEmbedding (comap (lmul' R (S := S)).toRingHom) ∧
     Topology.IsClosedEmbedding (comap (lmul' R (S := S)).toRingHom)) ∧
    ∀ ⦃B : Type⦄ [CommRing B] [Algebra K B] (p : R →ₐ[K] B),
      ∃ (D : Type) (_ : CommRing D) (_ : Algebra K D) (g : B →ₐ[K] D) (q : S →ₐ[K] D),
        Cartesian f p g q ∧ Certificate g ∧ Fppf g.toRingHom ∧
        Function.Surjective (PrimeSpectrum.comap g.toRingHom) := by
  let := f.toRingHom.toAlgebra
  let : IsScalarTower K R S := IsScalarTower.of_algebraMap_eq fun k => (f.commutes k).symm
  let := Algebra.FiniteType.of_restrictScalars_finiteType K R S
  let := Algebra.FiniteType.isNoetherianRing K S
  have hq : SquareZero R S := (certificate_iff.mp hc).2
  exact ⟨isOpenMap hc,isQuotientMap hc hf,(diagonal_embedding hq).symm,fun _ _ _ =>
    pullback hc hf⟩

open CharTwo.AffineGroup CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.TangentAndRees
open _root_.PhaseTwo.Span PhaseTwo.Orbit

universe u
variable {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CharP K 2] [IsAlgClosed K] {G : AffineGroup K A} {F : G.Flag}

/-- All conclusions of Theorem C with the same residual labels and
dimensions for the strengthened neighbourhoods. -/
theorem theoremC_neighborhoods (red : G.Reductive) (d : F.Data) :
    OrbitClosures.{u} red d ∧
    ∀ (x x₀ : Null G) (c : GroupCoord red x →ₐ[K] K) (Lx : Coord x.property →ₐ[K] K),
      c.comp (groupRestrict red x) = (expPoint red x₀).val.eval →
      Lx.comp (lieRestrict x) = G.model.atVector x₀.val →
      (expPoint red x₀).val ≠ 1 → SchemeProducts d x₀ c Lx :=
  ⟨theoremC red d,fun _ _ _ _ => scheme_products d⟩


end
end PhaseTwo.EtaleNeighborhood
