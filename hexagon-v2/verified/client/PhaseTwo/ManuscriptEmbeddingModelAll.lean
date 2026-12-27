import PhaseTwo.ManuscriptEmbeddingModelNormal
import PhaseTwo.ManuscriptEmbeddingGlobal

/-!
# The orbit-closure normality assertion of Theorem 8.6 on projective charts
-/
namespace PhaseTwo.ManuscriptEmbedding.Model
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace CharTwo.Symbol
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.FaceData
open PhaseTwo.Orbit

/-- Every invariant irreducible closed subvariety is normal, tested on
standard affine opens in equivariant projective coordinates. The map q
is the restriction from the open to its intersection with the subvariety. -/
def NormalClosures (X : G.AlgebraAction R) : Prop :=
  ∃ (_ : IsDomain R) (_ : CharP R 2), ∀ (E : Type) [Field E] [Algebra K E]
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E],
    ∀ (T : Subalgebra K E) [IsFractionRing T E] [Algebra.FiniteType K T]
    [IsIntegrallyClosed T], Boundary X T →
    ∀ (S : Type) [CommRing S] [Algebra K S] [IsDomain S] (q : T →ₐ[K] S),
    Function.Surjective q → InvariantPoint X (RingHom.ker q) →
    Coordinates X q → IsIntegrallyClosed S

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem normal_closures [IsNoetherianRing R] (red : G.Reductive)
    (h : OnCharts d X C) : NormalClosures X := by
  obtain ⟨h₁,h₂,h₃⟩ := h.all
  refine ⟨h₁,h₂,?_⟩
  intro E _ _ _ _ _ T _ _ _ hb S _ _ _ q hq hp hc
  let := Algebra.FiniteType.isNoetherianRing K T
  obtain ⟨D,hD,hd,_⟩ := h₃ E
  exact normal red d hD hd.one hb hq hp hc

theorem theorem8_6_normal (red : G.Reductive) (d : F.Data) (x : Null G) :
    NormalClosures (firstUntwist (lieAct red x) red.smooth) ∧
    NormalClosures (firstUntwist (groupAction red x) red.smooth) := by
  obtain ⟨_,_,h⟩ := theorem8_6_splitting red d
  obtain ⟨⟨_,_,l⟩,⟨_,_,g⟩⟩ := h x
  obtain ⟨_,⟨_,hl,hg⟩,_⟩ := paired_face.{0} red d x
  let := hl.ring.finite
  let := hg.ring.finite
  let h₁ : IsNoetherianRing (Untwist K (lieRing red x)) :=
    Algebra.FiniteType.isNoetherianRing K (lieRing red x)
  let h₂ : IsNoetherianRing (Untwist K (groupAction red x).firstInvariants) :=
    Algebra.FiniteType.isNoetherianRing K (groupAction red x).firstInvariants
  exact ⟨normal_closures red l,normal_closures red g⟩

end
end PhaseTwo.ManuscriptEmbedding.Model
