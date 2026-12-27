import CharTwo.VertexMatrixConeDerivative
import CharTwo.LocalBasisChange

/-!
# Universal matrix on the Lie algebra

The polynomial differential on every matrix entry gives the corresponding
entry of the matrix square. The entries of that square generate precisely
the restricted equations, before taking radicals.
-/
namespace CharTwo.AffineGroup.Representation
open MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K A M S ι : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [CommRing S] [Algebra K S]
    {G : AffineGroup K A}

def zeroEntries (P : Matrix ι ι S) : Ideal S :=
  Ideal.span (Set.range fun ij : ι × ι => P ij.1 ij.2)

theorem zeroEntries_iff {T : Type} [CommRing T] [Algebra K T] (P : Matrix ι ι S)
    (p : S →ₐ[K] T) : zeroEntries P ≤ RingHom.ker p ↔ P.map p = 0 := by
  rw [zeroEntries,Ideal.span_le]
  constructor
  · intro h
    exact Matrix.ext fun i j => h ⟨(i,j),rfl⟩
  rintro h _ ⟨⟨i,j⟩,rfl⟩
  exact congrArg (fun m : Matrix ι ι T => m i j) h

variable [CharP K 2] [Algebra.FiniteType K A]
    (V : G.Representation M) (b : Module.Basis ι K M)

def genericTangent : Matrix ι ι G.Q := V.matrixOf b G.linearJet

theorem genericTangent_apply (i j : ι) :
    V.genericTangent b i j = G.linearJet (V.entry b i j) := rfl

theorem genericTangent_homogeneous (i j : ι) :
    (V.genericTangent b i j).IsHomogeneous 1 :=
  G.model.linear_hom (G.jetCovector _)

theorem genericTangent_map (p : G.Q →ₐ[K] S) :
    (V.genericTangent b).map p = V.matrixOf b (G.vector p) := rfl

theorem genericTangent_eval (v : G.lie) :
    (V.genericTangent b).map (G.model.atVector v) = V.lieMatrix b v := by
  apply Matrix.ext
  intro i j
  rw [Matrix.map_apply,genericTangent_apply,G.linearJet_apply,Restricted.atVector_linear]
  rfl

variable [Fintype ι]

theorem genericTangent_derivative (v : G.lie) :
    (V.genericTangent b).map (G.adjoint.deriv v) =
      V.genericTangent b * (V.lieMatrix b v).map (algebraMap K G.Q) -
        (V.lieMatrix b v).map (algebraMap K G.Q) * V.genericTangent b := by
  rw [genericTangent,←adjoint_slope_matrix]
  apply Matrix.ext
  intro i j
  rw [Matrix.map_apply,matrixOf_apply,matrixOf_apply]
  change G.slope v (G.vector G.adjCoact (V.entry b i j)) = _
  rw [G.adjCoact_vector]
  rfl

variable [DecidableEq ι]

theorem genericTangent_square :
    (V.genericTangent b).map G.polyD.d = V.genericTangent b ^ 2 := by
  rw [sq,genericTangent,←matrixOf_conv]
  exact Matrix.ext fun i j => G.linearJet_square (V.entry b i j)

theorem genericTangent_square_eval (p : G.Q →ₐ[K] S) :
    (V.genericTangent b ^ 2).map p = V.matrixOf b (G.vector p) ^ 2 := by
  rw [sq,Matrix.map_mul,genericTangent_map,sq]

namespace FaithfulOnTests
variable {V} (h : V.FaithfulOnTests)
include h

theorem vector_zero_iff (p : G.Q →ₐ[K] S) :
    G.polyD.equations ≤ RingHom.ker p ↔ V.matrixOf b (G.vector p)^2 = 0 :=
  (G.vector_equations p).trans (h.square_zero_iff b (G.vector_derives p))

theorem reduced_vector_zero_iff [IsReduced S] (p : G.Q →ₐ[K] S) :
    G.polyD.equations.radical ≤ RingHom.ker p ↔ V.matrixOf b (G.vector p)^2 = 0 :=
  (G.vector_reduced_equations p).trans (h.square_zero_iff b (G.vector_derives p))

theorem square_ideal :
    G.polyD.equations = zeroEntries (V.genericTangent b ^ 2) := by
  let I := zeroEntries (V.genericTangent b ^ 2)
  let p := Ideal.Quotient.mkₐ K I
  have hk : I ≤ RingHom.ker p := fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have hs : (V.genericTangent b ^ 2).map p = 0 := (zeroEntries_iff _ p).mp hk
  rw [genericTangent_square_eval] at hs
  apply le_antisymm
  · intro x hx
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((h.vector_zero_iff b p).mpr hs hx)
  rw [←genericTangent_square,zeroEntries,Ideal.span_le]
  rintro _ ⟨⟨i,j⟩,rfl⟩
  exact Ideal.subset_span ⟨V.genericTangent b i j,rfl⟩

end FaithfulOnTests
end
end CharTwo.AffineGroup.Representation
