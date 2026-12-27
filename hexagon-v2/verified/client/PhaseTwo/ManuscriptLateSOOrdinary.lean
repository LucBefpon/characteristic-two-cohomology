import PhaseTwo.ManuscriptLateSOClosure
import PhaseTwo.ManuscriptLateSODegree

/-! # Corollary 12.4, the ordinary coordinate algebra of the orthogonal rank locus -/
namespace PhaseTwo.ManuscriptLate.SO
noncomputable section
open Finset Minors
open Pf (pointP Mat Alternating Cuts)
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 960000
variable {α β R S K : Type} [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R} {alt : Bool}
open scoped Matrix
open Pf (Rect select Polys evaluation pointV)
open CharTwo.AffineGroup.Representation
attribute [local instance] Sp.finite
variable [CharP K 2]
open CharTwo CharTwo.Vertex CharTwo.Vertex.FRegular CharTwo.FamilyFields PhaseTwo.Clauses

omit [CharP K 2] in
theorem rows_map (T : End n alt R) (φ : R →+* S) :
    (rows T).map φ = rows (T.map φ) := by
  have he : (stack alt (sympJ R n) 0).map φ = stack alt (sympJ S n) 0 := by
    ext i j
    cases i with
    | inl i => exact congrArg (fun m => m i j) (Sp.transport φ n)
    | inr => exact map_zero φ
  rw [rows,Matrix.map_mul,he,rows]

theorem vector_map (T : End n alt R) (φ : R →+* S) :
    (fun i => φ (vector T i)) = vector (T.map φ) := by
  cases alt
  · exact congrArg (fun m : Matrix (Index n false) (Letter n) S => m (.inr ⟨0,by decide⟩))
      (rows_map T φ)
  exact funext fun _ => map_zero φ

theorem matrix_map (T : End n alt R) (φ : R →+* S) :
    (matrix T).map φ = matrix (T.map φ) :=
  congrArg (fun m : Matrix (Index n alt) (Letter n) S => m.submatrix Sum.inl id) (rows_map T φ)

variable (K)

def matrixIdeal (n r : ℕ) (alt : Bool) : Ideal (MatPoly (Index n alt) K) :=
  ⨅ (T : End n alt K) (_ : OnLocus r T), RingHom.ker (evalMatrix T)

abbrev Ordinary (n r : ℕ) (alt : Bool) :=
  MatPoly (Index n alt) K ⧸ matrixIdeal K n r alt

def translate (n r : ℕ) (alt : Bool) : MatPoly (Index n alt) K →ₐ[K] Locus K n r alt :=
  (Ideal.Quotient.mkₐ K _).comp (evalMatrix (universalOp K n alt))

theorem translate_kernel (n r : ℕ) (alt : Bool) :
    RingHom.ker (translate K n r alt) = matrixIdeal K n r alt := by
  ext z
  change Ideal.Quotient.mk (locusIdeal K n r alt) (evalMatrix (universalOp K n alt) z) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem,locus_test]
  simp only [matrixIdeal,Ideal.mem_iInf,RingHom.mem_ker]
  constructor
  · intro h T ht
    obtain ⟨P,v,hp,rfl⟩ := (locus_coordinates _).mp ht
    rw [← eval_operator hp.1]
    exact h P v hp
  intro h P v hp
  rw [← AlgHom.comp_apply,eval_operator hp.1]
  exact h _ ((locus_coordinates _).mpr ⟨P,v,hp,rfl⟩)

omit [CharP K 2] in
theorem translate_onto (n r : ℕ) (alt : Bool) :
    Function.Surjective (translate K n r alt) := by
  let T := variableMatrix (Index n alt) K
  let q := evaluation K (matrix T) (vector T)
  intro x
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (locusIdeal K n r alt) x
  refine ⟨q a,?_⟩
  change Ideal.Quotient.mk _ (evalMatrix (universalOp K n alt) (q a)) = Ideal.Quotient.mk _ a
  rw [Ideal.Quotient.eq,locus_test]
  intro P v hp
  let φ := evalMatrix (K := K) (operator alt P v)
  have he : φ.comp q = evaluation K P v := by
    have hm := matrix_map T φ.toRingHom
    have hv := vector_map T φ.toRingHom
    have ht : T.map φ = operator alt P v := variableMatrix_eval _
    obtain ⟨hP,hV⟩ := recover_pair P hp.2.1
    simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,ht,hP,hV] at hm hv
    rw [show q = evaluation K (matrix T) (vector T) from rfl,Pf.eval_comp,hm,hv]
  rw [map_sub,← AlgHom.comp_apply,eval_operator hp.1,← AlgHom.comp_apply,he,sub_self]

theorem ordinary_iso (n r : ℕ) (alt : Bool) : Nonempty (Ordinary K n r alt ≃ₐ[K] Locus K n r alt) := by
  have h : RingHom.ker (Ideal.Quotient.mkₐ K (matrixIdeal K n r alt)) =
      RingHom.ker (translate K n r alt) := by
    rw [translate_kernel]
    ext a
    exact Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨e,_⟩ := Sp.presented_iso _ (Ideal.Quotient.mkₐ_surjective K _) _ (translate_onto K n r alt) h
  exact ⟨e⟩

theorem ordinary_rank [IsAlgClosed K] (hr : 1 ≤ r) (hn : r ≤ n) (he : alt = true → Even r) :
    IsIntegrallyClosed (Ordinary K n r alt) ∧ Gorenstein (Ordinary K n r alt) ∧
      StronglyFRegular (Ordinary K n r alt) ∧
    (∀ f : MatPoly (Index n alt) K, f ∈ matrixIdeal K n r alt ↔
      ∀ T : End n alt K, Conjugate (reference alt n r K) T → evalMatrix T f = 0) := by
  obtain ⟨e⟩ := ordinary_iso K n r alt
  obtain ⟨h₁,h₂,h₃⟩ := singularities K n r alt
  have hs := SplittingDomain.of_stronglyFRegular h₃
  let := hs.domain
  have h := hs.of_equiv e.toRingEquiv
  let := h.domain
  let := Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K (matrixIdeal K n r alt))
    (Ideal.Quotient.mkₐ_surjective _ _)
  refine ⟨IsIntegrallyClosed.of_equiv e.symm.toRingEquiv,gorenstein_equiv e.toRingEquiv h₂,
    StronglyFRegular.of_affine K h.strong,fun f => ?_⟩
  simpa only [matrixIdeal,Ideal.mem_iInf,RingHom.mem_ker] using orbit_closure hr hn he f

end
end PhaseTwo.ManuscriptLate.SO
