import PhaseTwo.UpperFieldDescent
import PhaseTwo.UpperFieldEquations
import PhaseTwo.UpperFieldRising
import PhaseTwo.UpperFieldWeight
import PhaseTwo.HeightTwist
import CharTwo.VertexUpperScheme

/-!
# The smooth upper subgroup of a split Frobenius twist over the ground field

We only need the split torus parametrization over the ground field.
After extension, all algebra-valued points agree with the contracted
subgroup on the geometric flag transported along Frobenius.
-/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 590000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {H : AffineGroup K B}
    {r : ℕ}
variable {L : Type} [Field L] [Algebra K L] [CharP K 2] [CharP L 2] [IsAlgClosed L]
    [Algebra.FiniteType K A]
open HeightField
variable {F : (G.extendField L).Flag} {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
    (hs : Matches F σ) (red : G.Reductive) (d : F.Data)

include hs red

theorem Matches.chart (t : TorusPoints L F.rank) :
    (σ.scalarExtension L).point (squared K t) =
      ((frobTransport red L).flag F).T.τ (t * t) := by
  have h := (frobTransport red L).flag_chart F t
  rw [tuple_frob,frob_points] at h
  exact (hs t).trans h.symm

theorem Matches.ideal :
    (groundIdeal σ d.twiceRho).map (Scalar.incl K L (Relative.Twist K A)) =
      Hull.ideal (((frobTransport red L).flag F).T.rising d.twiceRho) :=
  ground_hull (hs.chart red) (twist_red red).smooth d.twiceRho

def Matches.subgroup : G.frobeniusTwist.SubgroupEquations :=
  descend (hs.ideal red d)

theorem Matches.subgroup_ideal :
    (hs.subgroup red d).ideal = groundIdeal σ d.twiceRho := rfl

theorem Matches.subgroup_base (S : Type) [CommRing S] [Algebra L S] :
    (((hs.subgroup red d).incl.scalarExtension L).point (R := S)).range =
      ((Hull.incl (((frobTransport red L).flag F).T.rising d.twiceRho)).point (R := S)).range :=
  descend_extension (hs.ideal red d) S

theorem Matches.subgroup_smooth : (hs.subgroup red d).scheme.Smooth :=
  descend_smooth (hs.ideal red d) (((frobTransport red L).flag F).T.rising_connected d.twiceRho)

theorem Matches.subgroup_upper : Upper (hs.subgroup red d).incl F := by
  let := (hs.subgroup red d).immersion.finite_type
  refine ⟨separating_of_smooth _ (Smooth.extendField (G := (hs.subgroup red d).scheme) L
    (hs.subgroup_smooth red d)),?_⟩
  intro z
  change z ∈ (((hs.subgroup red d).incl.scalarExtension L).point (R := L)).range ↔ _
  rw [hs.subgroup_base red d,Hull.rational _ (Torus.rising_closed _ _)]
  obtain ⟨x,rfl⟩ := (frobTransport red L).points.surjective z
  rw [(frobTransport red L).rising F.T d.twiceRho, (d.radicals (red.extendField L)).1]
  constructor
  · exact fun hx => ⟨x,hx,rfl⟩
  rintro ⟨y,hy,h⟩
  have e : y = x := (frobTransport red L).points.injective h
  exact e ▸ hy

end PhaseTwo.UpperField
