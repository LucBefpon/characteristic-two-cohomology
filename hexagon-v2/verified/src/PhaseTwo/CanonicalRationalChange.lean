import PhaseTwo.CanonicalRationalData
import PhaseTwo.CanonicalRationalIntrinsic

/-!
# Simultaneous coaction comparison under extension of the ground field

The canonical piece comparison is the actual map obtained by extending
functionals on local cohomology. Its direct sum agrees with the module
map defined by the two generators.
-/

noncomputable section
namespace PhaseTwo.CanonicalField
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {U : IndexedAlgebra K R ℤ} {X : G.AlgebraAction R}
    {D : ℕ} {p i j : ℤ} {w : Omega U D p}
variable {W : G.Representation (sections U D)}
    {Z : ∀ j, G.Representation (Omega U D j)} {hX : Graded U X} {I : Internal U}
variable {L S : Type} [Field L] [Algebra K L] [CommRing S] [Algebra L S]
    {e : R →+* S} {V : IndexedAlgebra L S ℤ} {Y : (G.extendField L).AlgebraAction S}
    {h : Scalar.Extends K L e} {J : Internal V} {hY : Graded V Y}
    {W' : (G.extendField L).Representation (sections V D)}
    {Z' : ∀ j, (G.extendField L).Representation (Omega V D j)}
    [CharP L 2] [IsNoetherianRing R]

structure CoactionComparison (c : Compatible h U V) (I : Internal U) (J : Internal V)
    (hw : Generates w) (hz : Generates (c.omegaUp J w))
    (W : G.Representation (sections U D)) (Z : ∀ j, G.Representation (Omega U D j))
    (W' : (G.extendField L).Representation (sections V D))
    (Z' : ∀ j, (G.extendField L).Representation (Omega V D j)) : Prop where
  total : ∀ x, W'.coact (sectionsChange h I J hw hz x) =
      coactChange (N := ↥(sections V D)) W (sectionsChange h I J hw hz).toLinearMap x
  degree : ∀ j x, (Z' j).coact (c.omegaChange J D j x) =
      coactChange (Z j) (c.omegaChange J D j) x
  component : ∀ j x, (sectionsChange h I J hw hz x).val j =
      c.omegaChange J D j ((sectionEval U D j).baseChange L x)

theorem CanonicalActions.change (c : Compatible h U V) {hw : Generates w}
    {hz : Generates (c.omegaUp J w)}
    (a : CanonicalActions hX I hw W Z) (b : CanonicalActions hY J hz W' Z')
    (he : ∀ x, Y.ρ (e x) = h.coactionMap A (X.ρ x)) :
    CoactionComparison c I J hw hz W Z W' Z' :=
  ⟨sections_coaction h I J hw hz a.backward b.backward he,
    fun j => c.omega_coaction J hw hz (sub_add_cancel j p)
      (a.piece _) (b.piece _) he,
    c.sections_component J I hw hz⟩

theorem CanonicalActions.extended (c : Compatible h U V) (J : Internal V) (hY : Graded V Y)
    {hw : Generates w} (hz : Generates (c.omegaUp J w))
    (hg : ∀ g, hY.omegaAction D p g (c.omegaUp J w) = c.omegaUp J w)
    (hs : ∀ i (u : (G.extendField L).Dual) (b : V.space i), Y.rep.action u b.val ∈ V.space i)
    (he : ∀ x, Y.ρ (e x) = h.coactionMap A (X.ρ x))
    (a : CanonicalActions hX I hw W Z) :
    ∃ (W' : (G.extendField L).Representation (sections V D))
      (Z' : ∀ j, (G.extendField L).Representation (Omega V D j)),
      CanonicalActions hY J hz W' Z' ∧ CoactionComparison c I J hw hz W Z W' Z' := by
  obtain ⟨W',Z',b⟩ := canonical_actions hY J hz hg hs
  exact ⟨W',Z',b,a.change c b he⟩

end PhaseTwo.CanonicalField
