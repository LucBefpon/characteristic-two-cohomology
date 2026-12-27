import PhaseTwo.CartanPieceHom
import PhaseTwo.CartanRelative

/-!
# The field and the representation of a rational weight label

A summand is the restriction of scalars of a form of the induced module
over the stabilizer field. Every equivariant endomorphism of the summand
is the action of a unique scalar in that field.
-/
namespace PhaseTwo.WeightBlock
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice GroundSection
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} [CommRing R] [Algebra K R]
variable {E L : Type} [Field E] [Algebra K E] [CharP E 2]
    [Field L] [Algebra E L] [CharP L 2] [IsAlgClosed L]
    {F : ((G.extendField E).extendField L).Flag} {d : F.Data}
    {X : G.AlgebraAction R} {J : ℤ → Submodule K R} {P : ℕ → Submodule K R}
namespace Chart
variable (u : Chart X J P d)
variable [Algebra.FiniteType K A] (red : G.Reductive)
    {σ : (splitTorus E F.rank).Hom (G.extendField E).frobeniusTwist} (hs : UpperField.Matches F σ)
variable [FiniteDimensional K E] [IsGalois K E]

omit [FiniteDimensional K E] [IsGalois K E] in
theorem intertwines (i : d.Λ) :
    (HeightField.action E X).rep.Intertwines (HeightField.action E X).rep
      ((u.system red hs).pr i) :=
  u.equivariant red i

def space (i : d.Λ) := (u.system red hs).fixedSpace i

def representation (i : d.Λ) :
    G.Representation ((u.system red hs).piece ((u.system red hs).index i)) :=
  (u.system red hs).pieceRep (u.intertwines red hs i)

def fieldRepresentation (i : d.Λ) :
    (G.extendField ((u.system red hs).field i)).Representation (u.space red hs i) :=
  (u.system red hs).fixedRep (u.intertwines red hs i)

def sectionEquiv (i : d.Λ) :
    E ⊗[(u.system red hs).field i] (u.space red hs i) ≃ₗ[E] induced d i.val :=
  ((u.system red hs).extendEquiv i).trans (rangeEquiv u.iso i)

theorem field_dimension (i : d.Λ) :
    Module.finrank ((u.system red hs).field i) (u.space red hs i) =
      Module.finrank L (d.nabla i.val) :=
  ((u.system red hs).fixedSpace_finrank i).trans (size u.iso (red.extendField E) hs i)

theorem scalar (i : d.Λ) (T : Module.End K ((u.system red hs).piece ((u.system red hs).index i))) :
    (u.representation red hs i).Intertwines (u.representation red hs i) T ↔
      ∃! c, (u.system red hs).fieldAction i c = T :=
  scalar_iff_end _ (u.intertwines red hs i) (u.gradeHeight red hs) T (u.commutant red hs)

theorem idempotents (i : d.Λ) (T : Module.End K ((u.system red hs).piece ((u.system red hs).index i)))
    (h : (u.representation red hs i).Intertwines (u.representation red hs i) T)
    (hi : T.comp T = T) : T = 0 ∨ T = 1 :=
  indecomposable _ (u.intertwines red hs i) (u.gradeHeight red hs) T (u.commutant red hs) h hi

theorem hom (i j : d.Λ)
    (T : (u.system red hs).piece ((u.system red hs).index i) →ₗ[K]
      (u.system red hs).piece ((u.system red hs).index j))
    (h : (u.representation red hs i).Intertwines (u.representation red hs j) T)
    (he : d.height i.val = d.height j.val)
    (hn : (u.system red hs).index i ≠ (u.system red hs).index j) : T = 0 :=
  hom_zero _ (u.intertwines red hs i) (u.gradeHeight red hs)
    (u.intertwines red hs j) T (u.commutant red hs) h he hn

end Chart
end
end PhaseTwo.WeightBlock
