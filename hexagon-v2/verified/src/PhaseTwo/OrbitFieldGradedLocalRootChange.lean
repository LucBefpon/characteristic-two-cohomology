import PhaseTwo.OrbitFieldGradedLocalRootFunctor

/-! # Scalar extension of each individual integration morphism -/
namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.Symbol Multiplicity
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000
open CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open Orbit SquarePair LineField OrbitField _root_.PhaseTwo.Span
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] {red : G.Reductive} {x : Null (G.extendField L)}
    {I : Ideal G.Cone} {J : Ideal G.Involutions}
    (f : Forms red I J x)

variable {u u' : (G.Involutions ⧸ J) →ₐ[K] G.Cone ⧸ I}
    {v v' : (G.Cone ⧸ I) →ₐ[K] G.Involutions ⧸ J}

variable (M : Type) [Field M] [Algebra K M] [CharP M 2]

section
variable {B C D R : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    [CommRing D] [Algebra M D] [CommRing R] [Algebra M R] {i : B →+* D} {j : C →+* R}

def scalarArrow (h : Scalar.Extends K M i) (k : Scalar.Extends K M j) (u : B →ₐ[K] C) :
    D →ₐ[M] R :=
  k.equiv.toAlgHom.comp ((Algebra.TensorProduct.map (AlgHom.id M M) u).comp h.equiv.symm.toAlgHom)

omit [CharP K 2] [CharP M 2] in
theorem scalarArrow_apply (h : Scalar.Extends K M i) (k : Scalar.Extends K M j)
    (u : B →ₐ[K] C) (b : B) : scalarArrow M h k u (i b) = j (u b) := by
  change k.equiv (Algebra.TensorProduct.map (AlgHom.id M M) u (h.equiv.symm _)) = _
  rw [← h.equiv_one,h.equiv.symm_apply_apply,Algebra.TensorProduct.map_tmul,AlgHom.id_apply,
    k.equiv_one]
end

theorem scalarLie (red : G.Reductive) (T : Ideal G.Cone) :
    Scalar.Extends K M (Scalar.quotient (G.scalarCone M red.smooth) (I := T) rfl) := by
  let := (Geometric.reductions (R := M) red).1
  exact (G.scalarCone_extends M red.smooth).quotient_map T

omit [CharP M 2] in
theorem scalarGroup (red : G.Reductive) (T : Ideal G.Involutions) :
    Scalar.Extends K M (Scalar.quotient (G.scalarI M) (I := T) rfl) := by
  let := (Geometric.reductions (R := M) red).2
  exact (G.scalarI_extends M).quotient_map T

theorem Exponential.change (hu : Exponential red u) :
    Exponential (red.extendField M) (scalarArrow M (scalarGroup M red J) (scalarLie M red I) u) := by
  let p := Ideal.Quotient.mkₐ M (I.map (G.scalarCone M red.smooth))
  let q := (scalarArrow M (scalarGroup M red J) (scalarLie M red I) u).comp
    (Ideal.Quotient.mkₐ M (J.map (G.scalarI M)))
  suffices h : p.comp (onCone (red.extendField M)) = q.comp (onGroup (red.extendField M)) from
    fun a => DFunLike.congr_fun h a
  apply FieldTest.ext (G.scalarExt_extends M)
  intro a
  simp only [AlgHom.comp_apply]
  rw [← cone_field red,← group_field red]
  exact (congrArg (Scalar.quotient (G.scalarCone M red.smooth) (I := I) rfl) (hu a)).trans
    (scalarArrow_apply M (scalarGroup M red J) (scalarLie M red I) u _).symm

theorem Logarithm.change (hv : Logarithm red v) :
    Logarithm (red.extendField M) (scalarArrow M (scalarLie M red I) (scalarGroup M red J) v) := by
  let p := (scalarArrow M (scalarLie M red I) (scalarGroup M red J) v).comp
    (Ideal.Quotient.mkₐ M (I.map (G.scalarCone M red.smooth)))
  let q := Ideal.Quotient.mkₐ M (J.map (G.scalarI M))
  suffices h : p.comp (onCone (red.extendField M)) = q.comp (onGroup (red.extendField M)) from
    fun a => DFunLike.congr_fun h a
  apply FieldTest.ext (G.scalarExt_extends M)
  intro a
  simp only [AlgHom.comp_apply]
  rw [← cone_field red,← group_field red]
  exact (scalarArrow_apply M (scalarLie M red I) (scalarGroup M red J) v
    (Ideal.Quotient.mk I (onCone red a))).trans
    (congrArg (Scalar.quotient (G.scalarI M) (I := J) rfl) (hv a))

end
end PhaseTwo.OrbitFieldGradedLocal
