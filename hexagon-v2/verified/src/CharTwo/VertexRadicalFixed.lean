import CharTwo.VertexFixedVectors
import CharTwo.VertexGeometricCriterion

/-!
# A matrix-independent scheme criterion for reductivity

Test smooth connected normal closed subgroup schemes whose rational
representations have nonzero fixed vectors whenever nonzero. This
standard condition agrees with simultaneous unitriangularity, and
with the point and test-algebra matrix conditions. These comparisons
are over the algebraically closed geometric field.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] (G : AffineGroup K A)

def FixedRadical : Prop :=
  ∀ {B : Type} [CommRing B] [Algebra K B] (D : AffineGroup K B) (f : D.Hom G),
    f.ClosedImmersion → D.Smooth → D.SchemeConnected → f.SchemeNormal →
      D.FixedVectors → D.TrivialScheme

def IntrinsicCriterion : Prop := G.Smooth ∧ G.SchemeConnected ∧ G.FixedRadical

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem schemeRadical_iff_fixed [IsReduced A] : G.SchemeRadical ↔ G.FixedRadical := by
  constructor
  · intro h B _ _ D f hf hs hc hn hu
    let := hf.finite_type
    exact h D f hf hs hc hn
      ((hf.fixed_iff G.separating_of_reduced (D.separating_of_smooth hs)).mp hu)
  intro h B _ _ D f hf hs hc hn hu
  let := hf.finite_type
  exact h D f hf hs hc hn
    ((hf.fixed_iff G.separating_of_reduced (D.separating_of_smooth hs)).mpr hu)

theorem rationalRadical_iff_fixed [IsReduced A] : Hull.RationalRadical G ↔ G.FixedRadical :=
  G.rationalRadical_iff_scheme.trans G.schemeRadical_iff_fixed

theorem fixedRadical_iff_unitriangular :
    G.FixedRadical ↔
      ∀ {B : Type} [CommRing B] [Algebra K B] (D : AffineGroup K B) (f : D.Hom G),
        f.ClosedImmersion → D.Smooth → D.SchemeConnected → f.SchemeNormal →
          ∀ (M : Type) [AddCommGroup M] [Module K M] [Module.Finite K M]
            (V : D.Representation M), V.MatrixEmbedding → V.Unitriangular → D.TrivialScheme := by
  constructor
  · intro h B _ _ D f hf hs hc hn M _ _ _ V hv hu
    let := hf.finite_type
    exact h D f hf hs hc hn ((fixedVectors_iff_unitriangular (D.separating_of_smooth hs)).mpr
      ⟨M,inferInstance,inferInstance,V,inferInstance,hv,hu⟩)
  intro h B _ _ D f hf hs hc hn hu
  let := hf.finite_type
  obtain ⟨M,_,_,V,hm,hv,hv'⟩ :=
    (fixedVectors_iff_unitriangular (D.separating_of_smooth hs)).mp hu
  let := hm
  exact h D f hf hs hc hn M V hv hv'

theorem reductive_iff_intrinsic : G.Reductive ↔ G.IntrinsicCriterion := by
  rw [G.reductive_iff_scheme]
  constructor
  · intro h
    let := Smooth.reduced (G := G) h.smooth
    exact ⟨h.smooth,h.connected,G.schemeRadical_iff_fixed.mp h.radical⟩
  rintro ⟨hs,hc,hr⟩
  let := Smooth.reduced (G := G) hs
  exact ⟨hs,hc,G.schemeRadical_iff_fixed.mpr hr⟩

omit [IsAlgClosed K] in
theorem reductive_iff_intrinsic_closure (L : Type) [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] [IsAlgClosed L] :
    G.Reductive ↔ (G.extendField L).IntrinsicCriterion := by
  let := CharP.of_ringHom_of_ne_zero (algebraMap K L) 2 (by decide)
  let := Algebra.FiniteType.baseChange (R := K) (A := A) L
  exact (G.reductive_iff_extend L).trans (G.extendField L).reductive_iff_intrinsic

end
end CharTwo.AffineGroup
