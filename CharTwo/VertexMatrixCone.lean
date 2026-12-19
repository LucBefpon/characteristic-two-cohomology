import CharTwo.VertexMatrixConeNatural
import CharTwo.VertexMatrixConeDirectional

/-!
# Matrix interpretation of the reduced restricted nullcone of Theorem A

Over every ground field there is a finite-dimensional closed realization
as a subgroup of GL. In any such realization the tangent space is cut
out by the linearized subgroup equations and the restricted square is
ordinary matrix square. The coordinate-ring comparison includes the
grading, the conjugation action, and the first-kernel invariants.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false

variable {K A M S ι : Type} [Field K] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [AddCommGroup M] [Module K M] [CommRing S] [Algebra K S] {G : AffineGroup K A}

/-- No infinitude, perfection, reducedness or smoothness assumptions. -/
theorem closed_matrix_exists (G : AffineGroup K A) :
    ∃ (W : Submodule K A) (V : G.Representation W) (n : ℕ)
      (b : Module.Basis (Fin n) K W), V.ClosedInGL b ∧
        ∀ (S : Type) [CommRing S] [Algebra K S], Function.Injective (V.pointGL b S) := by
  obtain ⟨W,hf,V,h,_⟩ := G.closed_linear_realization
  let := hf
  exact ⟨W,V,_,Module.finBasis K W,h.closedInGL _,fun _ _ _ => h.onTests.gl_injective _⟩

namespace Representation
variable [CharP K 2] [Fintype ι] [DecidableEq ι] {V : G.Representation M} {b : Module.Basis ι K M}

/-- A characterization using only the polynomial relations defining
the group in GL and the entries of m. -/
theorem ClosedInGL.reduced_matrix_points (h : V.ClosedInGL b) [IsReduced S] (m : Matrix ι ι S) :
    (∃! p : G.Cone →ₐ[K] S, V.coneMatrix b p = m) ↔
      RingHom.ker (V.glCoordinates b).toRingHom ≤
        RingHom.ker (evalGL (K := K) (DualTest.identityPlus m) (DualTest.identityPlus (-m))).toRingHom
        ∧ m ^ 2 = 0 := by
  rw [←h.tangent_equations,←h.faithful.cone_image b]
  refine ⟨ExistsUnique.exists,?_⟩
  rintro ⟨p,rfl⟩
  exact ⟨p,rfl,fun q hq => h.faithful.cone_injective b hq⟩

/-- A single assertion for users of the coordinate-free statement. -/
structure MatrixSemantics (V : G.Representation M) (b : Module.Basis ι K M) : Prop where
  faithful : ∀ (S : Type) [CommRing S] [Algebra K S], Function.Injective (V.pointGL b S)
  tangent : ∀ (S : Type) [CommRing S] [Algebra K S], Function.Injective (V.tangentMatrix b S)
  lie : Function.Injective (V.lieMatrix b)
  square : ∀ v, V.lieMatrix b (G.rsq v) = V.lieMatrix b v ^ 2
  scalar_square : ∀ (S : Type) [CommRing S] [Algebra K S] (v : G.tangentVectors S),
    V.tangentMatrix b S (tangentSquare v) = V.tangentMatrix b S v ^ 2
  equations : G.polyD.equations = zeroEntries (V.genericTangent b ^ 2)
  points : ∀ (S : Type) [CommRing S] [Algebra K S] [IsReduced S] (m : Matrix ι ι S),
    (∃! p : G.Cone →ₐ[K] S, V.coneMatrix b p = m) ↔ m ∈ V.tangentImage b S ∧ m ^ 2 = 0
  conjugation : ∀ (s : G.Smooth) (S : Type) [CommRing S] [Algebra K S]
    (p : G.Cone →ₐ[K] S) (g : G.Point S),
    V.coneMatrix b ((G.coneAction s).point p g) =
      (V.pointMatrix b S g)⁻¹ * V.coneMatrix b p * V.pointMatrix b S g
  graded_ring : ∃ e : V.MatrixCone b ≃ₐ[K] G.Cone,
    (∀ p, e (V.matrixQuotient b p) = V.matrixToCone b p) ∧
      ∀ n x, e x ∈ G.coneDegree n ↔ x ∈ V.matrixDegree b n

theorem ClosedInGL.semantics (h : V.ClosedInGL b) : V.MatrixSemantics b where
  faithful _ _ _ := h.faithful.gl_injective b
  tangent _ _ _ := h.faithful.tangent_injective b
  lie := h.faithful.lie_injective b
  square := V.lieMatrix_rsq b
  scalar_square _ _ _ := V.tangentMatrix_square b
  equations := h.faithful.square_ideal b
  points := by
    intro S _ _ _ m
    rw [h.reduced_matrix_points,←h.tangent_equations]
  conjugation s _ _ _ := V.coneMatrix_conjugate b s
  graded_ring := ⟨h.coneRingEquiv,h.coneRingEquiv_mk,h.coneRingEquiv_degree⟩

end Representation

theorem matrix_semantics_exists (G : AffineGroup K A) [CharP K 2] :
    ∃ (W : Submodule K A) (V : G.Representation W) (n : ℕ)
      (b : Module.Basis (Fin n) K W), V.ClosedInGL b ∧ V.MatrixSemantics b := by
  obtain ⟨W,V,n,b,h,_⟩ := G.closed_matrix_exists
  exact ⟨W,V,n,b,h,h.semantics⟩

end
end CharTwo.AffineGroup

#print axioms CharTwo.AffineGroup.closed_matrix_exists
#print axioms CharTwo.AffineGroup.matrix_semantics_exists
#print axioms CharTwo.AffineGroup.Representation.ClosedInGL.semantics
#print axioms CharTwo.AffineGroup.Representation.ClosedInGL.reduced_matrix_points
#print axioms CharTwo.AffineGroup.Representation.matrix_derivative
#print axioms CharTwo.AffineGroup.Representation.ClosedInGL.invariant_commutator
#print axioms CharTwo.AffineGroup.Representation.ClosedInGL.matrixExt_all_cycles
#print axioms CharTwo.AffineGroup.Representation.ClosedInGL.matrixExt_rational
#print axioms CharTwo.AffineGroup.Representation.ClosedInGL.matrixExt_natural
#print axioms CharTwo.AffineGroup.Representation.ClosedInGL.matrixTate_rational
#print axioms CharTwo.AffineGroup.Representation.ClosedInGL.matrixTate_natural
