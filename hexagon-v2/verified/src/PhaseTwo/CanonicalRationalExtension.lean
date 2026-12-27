import PhaseTwo.CanonicalRationalChange
import PhaseTwo.CanonicalRationalGeometricAll

/-!
# The same sections and component actions after scalar extension

Each comparison simultaneously records the action on geometric points
and the equality of the extended coaction tensors.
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

structure ActionExtension (c : Compatible h U V) (I : Internal U) (J : Internal V)
    (hY : Graded V Y) (hw : Generates w)
    (W : G.Representation (sections U D)) (Z : ∀ j, G.Representation (Omega U D j)) : Prop where
  total : c.Matches J hY W
  degree : ∀ j, c.PieceMatches J hY (Z j)
  comparison : ∃ (hz : Generates (c.omegaUp J w))
      (W' : (G.extendField L).Representation (sections V D))
      (Z' : ∀ j, (G.extendField L).Representation (Omega V D j)),
      CanonicalActions hY J hz W' Z' ∧ CoactionComparison c I J hw hz W Z W' Z'

theorem CanonicalActions.extension (c : Compatible h U V) (J : Internal V) (hY : Graded V Y)
    {hw : Generates w} (a : CanonicalActions hX I hw W Z)
    (hu : Generates (c.omegaUp J w) ∧ ∀ g, hY.omegaAction D p g (c.omegaUp J w) = c.omegaUp J w)
    (hs : ∀ i (u : (G.extendField L).Dual) (b : V.space i), Y.rep.action u b.val ∈ V.space i)
    (he : ∀ x, Y.ρ (e x) = h.coactionMap A (X.ρ x)) :
    ActionExtension c I J hY hw W Z := by
  obtain ⟨hz,hg⟩ := hu
  exact ⟨c.matches J I hY hz hg he a.backward,
    fun j => c.omega_action J hY hz hg (sub_add_cancel j p) he (a.piece _),
    hz,a.extended c J hY hz hg hs he⟩

theorem CoactionComparison.unique {c : Compatible h U V} {hw : Generates w}
    {hz : Generates (c.omegaUp J w)}
    {W'' : (G.extendField L).Representation (sections V D)}
    {Z'' : ∀ j, (G.extendField L).Representation (Omega V D j)}
    (a : CoactionComparison c I J hw hz W Z W' Z')
    (b : CoactionComparison c I J hw hz W Z W'' Z'') :
    W' = W'' ∧ Z' = Z'' := by
  constructor
  · apply Bar.FiniteGroup.Comodule.ext
    intro x
    obtain ⟨x,rfl⟩ := (sectionsChange h I J hw hz).surjective x
    exact (a.total x).trans (b.total x).symm
  funext j
  apply Bar.FiniteGroup.Comodule.ext
  intro x
  have hs := (c.omegaChange_bijective J hz (j-p)).2
  rw [sub_add_cancel] at hs
  obtain ⟨x,rfl⟩ := hs x
  exact (a.degree j x).trans (b.degree j x).symm

end PhaseTwo.CanonicalField
