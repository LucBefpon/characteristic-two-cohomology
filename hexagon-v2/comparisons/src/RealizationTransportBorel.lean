import RealizationWordIso
import RealizationMatched

/-! # A compatible torus map preserves the positive Borel

The cocharacter defining the half is determined by its pairings on the
whole lattice. Contraction is functorial under a group morphism that
respects this cocharacter.
-/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Comparison
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Lattice Realization
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data}
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} (e : Match d E)
variable {C : Type} [CommRing C] [Algebra L C] {H' : AffineGroup L C}
  {D' : H'.Flag} {E' : D'.Data} (e' : Match d E')

theorem torus_rho (z : Lˣ) :
    torusMap e (cocharacter d.twiceRho z) = cocharacter E.twiceRho z := by
  funext j
  obtain ⟨a,ha⟩ := e.wt.surjective (unitVector j)
  have he : Lattice.pair (e.wt a) E.twiceRho = Lattice.pair a d.twiceRho := e.height a
  rw [← character_unit (torusMap e (cocharacter d.twiceRho z)) j,← character_unit (cocharacter E.twiceRho z) j,
    ← ha,transported_char,character_pair,character_pair,he]

variable (f : H.Hom H')
  (hf : ∀ t : TorusPoints L F.rank, f.point (D.T.τ (torusMap e t)) = D'.T.τ (torusMap e' t))
include hf

theorem map_rising {x : H.Point L} (hx : x ∈ D.T.rising E.twiceRho) :
    f.point x ∈ D'.T.rising E'.twiceRho := by
  intro c
  obtain ⟨p,hp,he⟩ := (show D.T.Collapses E.twiceRho x from hx) (f.pull c)
  refine ⟨p,hp.trans (f.counit c),fun z => ?_⟩
  rw [he,← f.point_eval,D.T.flow_eq,D'.T.flow_eq,map_mul,map_mul,map_inv,
    ← torus_rho e,hf,torus_rho e']

variable [CharZero L] [IsAlgClosed L] [Algebra.FiniteType L B] [IsDomain B]
  [Algebra.FiniteType L C] [IsDomain C] (g : Geometry E) (g' : Geometry E')
include g g' in
theorem map_plus {x : H.Point L} (hx : x ∈ D.plus) : f.point x ∈ D'.plus := by
  rw [← borelHalf g.support.positive (η := E.twiceRho) g.support.positive] at hx
  rw [← borelHalf g'.support.positive (η := E'.twiceRho) g'.support.positive]
  obtain ⟨_,⟨t,rfl⟩,u,hu,rfl⟩ := D.T.half_mem.mp hx
  obtain ⟨t,rfl⟩ := (torusMap e).surjective t
  rw [map_mul,hf]
  exact (D'.T.half _).mul_mem (D'.T.torus_half _ ⟨_,rfl⟩)
    (D'.T.rising_half _ (map_rising e e' f hf hu))

#print axioms torus_rho
#print axioms map_plus
end PhaseTwo.Manuscript.Forms.Comparison
