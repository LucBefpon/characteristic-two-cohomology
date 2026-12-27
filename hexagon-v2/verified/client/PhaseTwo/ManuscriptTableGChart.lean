import PhaseTwo.ManuscriptSubgroupsSpecialize
import CharTwo.VertexOrbitOpenDescent
import CharTwo.VertexOrbitOpenCartesian

/-!
# A principal lifting chart for the semisimple G₂ orbit

Generic freeness produces a chart on the closure. Purity there keeps
the fiber nonzero, so specialization gives a rational lift.
-/

noncomputable section
namespace PhaseTwo.ManuscriptTable.GTwo.SemisimpleClass

open CharTwo CharTwo.OrbitOpen
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 440000

variable {K R B : Type} [Field K] [IsAlgClosed K] [CommRing R] [Algebra K R]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B] [IsDomain B]

theorem chart_point (i : R →ₐ[K] B) (hi : Function.Injective i) :
    ∃ s : R, s ≠ 0 ∧ ∀ p : R →ₐ[K] K, p s ≠ 0 →
      ∃ q : B →ₐ[K] K, q.comp i = p := by
  obtain ⟨s,hs,hf⟩ := generic_free i hi
  refine ⟨s,hs,?_⟩
  intro p hp
  have hc : Covers p (charts i) := Ideal.eq_top_of_isUnit_mem _
    (Ideal.subset_span ⟨s,⟨hs,hf⟩,rfl⟩) (isUnit_iff_ne_zero.mpr hp)
  let := i.toAlgebra
  let := p.toAlgebra
  let : IsScalarTower K R B := IsScalarTower.of_algebraMap_eq fun c => (i.commutes c).symm
  let : IsScalarTower K R K := IsScalarTower.of_algebraMap_eq fun c => (p.commutes c).symm
  let T := K ⊗[R] B
  have hinj : Function.Injective (algebraMap K T) := Pure.injective (pure_change hi hc)
  let : Nontrivial T := ⟨⟨_,_,hinj.ne (zero_ne_one : (0 : K) ≠ 1)⟩⟩
  let v : B →ₐ[K] T :=
    (Algebra.TensorProduct.includeRight (R := R) (A := K) (B := B)).restrictScalars K
  refine ManuscriptSubgroups.specialize_lift i p v ?_
  intro a
  exact DFunLike.congr_fun (cartesian_of_tensor i p).square.symm a

theorem image_chart (f : R →ₐ[K] B) :
    ∃ a : R, f a ≠ 0 ∧ ∀ x : R →ₐ[K] K, (∀ b, f b = 0 → x b = 0) →
      x a ≠ 0 → ∃ y : B →ₐ[K] K, y.comp f = x := by
  let I := RingHom.ker f
  let i : (R ⧸ I) →ₐ[K] B := Ideal.Quotient.liftₐ I f (fun _ h => h)
  have hi : Function.Injective i := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro x hx
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  obtain ⟨s,hs,h⟩ := chart_point i hi
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective s
  refine ⟨a,(map_ne_zero_iff i hi).mpr hs,?_⟩
  intro x hx ha
  let p : (R ⧸ I) →ₐ[K] K := Ideal.Quotient.liftₐ I x hx
  obtain ⟨y,hy⟩ := h p ha
  exact ⟨y,AlgHom.ext fun b => DFunLike.congr_fun hy (Ideal.Quotient.mk I b)⟩

end PhaseTwo.ManuscriptTable.GTwo.SemisimpleClass
