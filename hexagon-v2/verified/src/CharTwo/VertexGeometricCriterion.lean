import CharTwo.DescentReductive
import CharTwo.VertexRadicalEquations

/-!
# Reductivity from a single scheme-theoretic geometric fiber

The criterion is smoothness, absence of nontrivial idempotents, and
triviality of the smooth connected unipotent radical in the sense of
closed group schemes. All three conditions are taken over a single
algebraic closure. No representation, flags or roots are input.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

structure SchemeCriterion (G : AffineGroup K A) : Prop where
  smooth : G.Smooth
  connected : G.SchemeConnected
  radical : G.SchemeRadical

/-- The same geometric condition with subgroup schemes specified by
equations, and one ambient matrix realization for every subgroup. -/
def EquationCriterion (G : AffineGroup K A) : Prop :=
  LiftsNilpotents K A ∧ (∀ e : A, IsIdempotentElem e → e = 0 ∨ e = 1) ∧
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module K M) (V : G.Representation M),
      Module.Finite K M ∧ V.MatrixEmbedding ∧ V.RadicalTest

variable [CharP K 2] [Algebra.FiniteType K A] (G : AffineGroup K A)

theorem reductive_iff_scheme [IsAlgClosed K] : G.Reductive ↔ G.SchemeCriterion := by
  constructor
  · intro h
    exact ⟨h.smooth,h.connected.scheme,
      Hull.RationalRadical.scheme (G := G) (h.radical K)⟩
  intro h
  let := Smooth.reduced (G := G) h.smooth
  exact G.reductive_iff_closed.mpr
    ⟨inferInstance,(h.connected.geometric h.smooth) K,SchemeRadical.ground h.radical⟩

theorem scheme_iff_equations [IsAlgClosed K] : G.SchemeCriterion ↔ G.EquationCriterion := by
  constructor
  · intro h
    obtain ⟨M,hm,V,hv,_⟩ := finite_matrix_embedding (G.separating_of_smooth h.smooth)
    let := hm
    exact ⟨G.smooth_iff_lifts_nilpotents.mp h.smooth,h.connected,
      M,inferInstance,inferInstance,V,hm,hv,hv.radical_iff.mp h.radical⟩
  rintro ⟨hs,hc,M,_,_,V,_,_,hv⟩
  exact ⟨G.smooth_iff_lifts_nilpotents.mpr hs,hc,hv.scheme⟩

theorem reductive_iff_equations [IsAlgClosed K] : G.Reductive ↔ G.EquationCriterion :=
  G.reductive_iff_scheme.trans G.scheme_iff_equations

variable (L : Type) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] [IsAlgClosed L]

theorem reductive_iff_scheme_closure : G.Reductive ↔ (G.extendField L).SchemeCriterion := by
  let := CharP.of_ringHom_of_ne_zero (algebraMap K L) 2 (by decide)
  let := Algebra.FiniteType.baseChange (R := K) (A := A) L
  exact (G.reductive_iff_extend L).trans (G.extendField L).reductive_iff_scheme

theorem reductive_iff_equations_closure : G.Reductive ↔ (G.extendField L).EquationCriterion := by
  let := CharP.of_ringHom_of_ne_zero (algebraMap K L) 2 (by decide)
  let := Algebra.FiniteType.baseChange (R := K) (A := A) L
  exact (G.reductive_iff_extend L).trans (G.extendField L).reductive_iff_equations

theorem matrix_iff_scheme_closure :
    G.MatrixCriterion L ↔ (G.extendField L).SchemeCriterion :=
  (G.reductive_iff_one_closure L).symm.trans (G.reductive_iff_scheme_closure L)

end
end CharTwo.AffineGroup
