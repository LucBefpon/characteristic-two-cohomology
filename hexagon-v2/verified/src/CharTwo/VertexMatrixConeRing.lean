import CharTwo.VertexMatrixConeRelations

/-!
# Coordinate ring of the reduced matrix nullcone

Start with one variable per matrix entry. Impose the linearized
defining equations of the group and the entries of the matrix square,
then take the radical. The resulting graded algebra is canonically
isomorphic to the cone in Theorem A.
-/
namespace CharTwo.AffineGroup.Representation
open MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K A M S ι : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} (V : G.Representation M) (b : Module.Basis ι K M)
    [Fintype ι] [DecidableEq ι]

def nullIdeal : Ideal (MatPoly ι K) :=
  V.linearRelations b ⊔ zeroEntries (variableMatrix ι K ^ 2)

abbrev MatrixCone := MatPoly ι K ⧸ (V.nullIdeal b).radical

def matrixQuotient : MatPoly ι K →ₐ[K] V.MatrixCone b :=
  Ideal.Quotient.mkₐ K _

def matrixDegree (n : ℕ) : Submodule K (V.MatrixCone b) :=
  (homogeneousSubmodule (ι × ι) K n).map (V.matrixQuotient b).toLinearMap

def universalMatrix : Matrix ι ι (V.MatrixCone b) :=
  (variableMatrix ι K).map (V.matrixQuotient b)

theorem universalMatrix_square : V.universalMatrix b ^ 2 = 0 := by
  rw [universalMatrix,sq,←Matrix.map_mul,←sq,←zeroEntries_iff]
  exact fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.le_radical (show _ ∈ V.nullIdeal b from Submodule.mem_sup_right hx))

theorem ClosedInGL.null_ideal_iff {V : G.Representation M} {b : Module.Basis ι K M}
    (h : V.ClosedInGL b) (m : Matrix ι ι S) :
    V.nullIdeal b ≤ RingHom.ker (evalMatrix (K := K) m) ↔ m ∈ V.tangentImage b S ∧ m^2 = 0 := by
  rw [nullIdeal,sup_le_iff,zeroEntries_iff,sq,Matrix.map_mul,variableMatrix_eval,sq]
  exact and_congr (h.linearRelations_iff m) Iff.rfl

variable [CharP K 2] [Algebra.FiniteType K A]

def matrixToCone : MatPoly ι K →ₐ[K] G.Cone :=
  G.polyD.restrict.comp (V.tangentRestriction b)

omit [Fintype ι] [DecidableEq ι] in
theorem matrixToCone_X (i j : ι) :
    V.matrixToCone b (X (i,j)) = G.polyD.restrict (G.linearJet (V.entry b i j)) := by
  rw [matrixToCone,AlgHom.comp_apply,tangentRestriction_X]

omit [Fintype ι] [DecidableEq ι] in
theorem matrixToCone_apply (p : G.Cone →ₐ[K] S) :
    p.comp (V.matrixToCone b) = evalMatrix (V.coneMatrix b p) :=
  V.tangentRestriction_comp b (p.comp G.polyD.restrict)

theorem tangent_square_entries :
    Ideal.map (V.tangentRestriction b) (zeroEntries (variableMatrix ι K ^ 2)) =
      zeroEntries (V.genericTangent b ^ 2) := by
  have e : (variableMatrix ι K ^ 2).map (V.tangentRestriction b) =
      V.genericTangent b ^ 2 := by
    rw [sq,Matrix.map_mul,tangentRestriction,variableMatrix_eval,sq]
  rw [←e,zeroEntries,zeroEntries,Ideal.map_span,←Set.range_comp]
  rfl

namespace ClosedInGL
variable {V b} (h : V.ClosedInGL b)
include h

/-- The scheme equations agree even before reduction. -/
theorem null_comap :
    Ideal.comap (V.tangentRestriction b) G.polyD.equations = V.nullIdeal b := by
  rw [h.faithful.square_ideal b,←tangent_square_entries,
    Ideal.comap_map_of_surjective' _ (h.faithful.tangent_surjective b),sup_comm,nullIdeal]
  exact congrArg (· ⊔ zeroEntries (variableMatrix ι K ^ 2)) h.tangent_ideal

theorem radical_kernel :
    RingHom.ker (V.matrixToCone b) = (V.nullIdeal b).radical := by
  rw [←h.null_comap,←Ideal.comap_radical]
  apply Ideal.ext
  intro p
  exact Ideal.Quotient.eq_zero_iff_mem

omit [DecidableEq ι] in
theorem matrixToCone_surjective : Function.Surjective (V.matrixToCone b) :=
  G.polyD.restrict_surjective.comp (h.faithful.tangent_surjective b)

/-- The comparison of coordinate rings for a closed realization in GL. -/
def coneRingEquiv : V.MatrixCone b ≃ₐ[K] G.Cone :=
  (Ideal.quotientEquivAlgOfEq K h.radical_kernel.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective h.matrixToCone_surjective)

theorem coneRingEquiv_mk (p : MatPoly ι K) :
    h.coneRingEquiv (V.matrixQuotient b p) = V.matrixToCone b p := by
  change h.coneRingEquiv (Ideal.Quotient.mk _ p) = _
  rw [coneRingEquiv,AlgEquiv.trans_apply,Ideal.quotientEquivAlgOfEq_mk,
    Ideal.quotientKerAlgEquivOfSurjective_mk]

theorem coneRingEquiv_matrix (p : G.Cone →ₐ[K] S) :
    (V.universalMatrix b).map (p.comp h.coneRingEquiv.toAlgHom) = V.coneMatrix b p := by
  apply Matrix.ext
  intro i j
  change p (h.coneRingEquiv (V.matrixQuotient b (X (i,j)))) = _
  rw [h.coneRingEquiv_mk,matrixToCone_X,coneMatrix_apply]

theorem coneRingEquiv_degree (n : ℕ) (x : V.MatrixCone b) :
    h.coneRingEquiv x ∈ G.coneDegree n ↔ x ∈ V.matrixDegree b n := by
  constructor
  · rintro ⟨q,hq,he⟩
    rw [←h.faithful.tangent_degree b n] at hq
    obtain ⟨p,hp,rfl⟩ := hq
    refine ⟨p,hp,h.coneRingEquiv.injective ?_⟩
    rw [AlgHom.toLinearMap_apply,h.coneRingEquiv_mk]
    exact he
  rintro ⟨p,hp,rfl⟩
  rw [AlgHom.toLinearMap_apply,h.coneRingEquiv_mk]
  exact ⟨V.tangentRestriction b p,(mem_homogeneousSubmodule _ _).mpr
    (V.tangentRestriction_homogeneous b ((mem_homogeneousSubmodule _ _).mp hp)),rfl⟩

end ClosedInGL
end
end CharTwo.AffineGroup.Representation
