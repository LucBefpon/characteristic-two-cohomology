import PhaseTwo.UpperFieldPairProjection
import PhaseTwo.UpperFieldParam
import CharTwo.VertexSchemeBorelCharacter

/-! # Characters of the split torus and the radical of a split product -/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 590000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {H : AffineGroup K B}

variable {C : Type} [CommRing C] [Algebra K C] {D : AffineGroup K C}
    {v : H.Hom G} {f : D.Hom G}
open Algebra.TensorProduct
variable {S : Type} [CommRing S] [Algebra K S]
    {L : Type} [Field L] [Algebra K L]
    {E : Subgroup ((G.extendField L).Point L)}
    (p : Decomposes (f.scalarExtension L) (v.scalarExtension L) E)
variable {r : ℕ}

def component (K : Type) [Field K] (i : Fin r) : (splitTorus K r).NaturalCharacter where
  hom S _ _ := (Pi.evalMonoidHom _ i).comp ((torusCoordinates K r).points S).toMonoidHom
  natural _ _ := Units.ext rfl

def latticeCharacter (K : Type) [Field K] (a : Lattice r) :
    (splitTorus K r).NaturalCharacter where
  hom S _ _ :=
    { toFun := fun x => ∏ i, (component K i).hom S x ^ a i
      map_one' := by simp
      map_mul' := fun x y => by simp only [map_mul,mul_zpow,Finset.prod_mul_distrib] }
  natural e x := by
    change ∏ i, (component K i).hom _ _ ^ a i =
      Units.map _ (∏ i, (component K i).hom _ _ ^ a i)
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ => by
      rw [(component K i).natural,map_zpow]

theorem character_param (a : Lattice r) (t : Fin r → Sˣ) :
    (latticeCharacter K a).hom S ⟨SplitMap.eval K t⟩ = ∏ i, t i ^ a i := by
  change ∏ i, SplitMap.tuple (SplitMap.eval K t) i ^ a i = _
  rw [SplitMap.tuple_eval]

theorem fixed_torus (h : H.FixedVectors) (a : H.Hom (splitTorus K r)) (x : H.Point S) :
    a.point x = 1 := by
  apply ((torusCoordinates K r).points S).injective
  refine Eq.trans ?_ (map_one ((torusCoordinates K r).points S)).symm
  exact funext fun i => h.character ((component K i).pullback a) x

variable {σ : (splitTorus K r).Hom G}
    (q : Decomposes (σ.scalarExtension L) (v.scalarExtension L) E)

theorem Decomposes.unipotent_radical (h : SmoothUnipotent v) (hn : Normalizes σ v) :
    q.injection.UnipotentRadical := by
  refine ⟨q.injection_closed h.closed,h.smooth,h.connected,?_,h.fixed,?_⟩
  · intro S _ _
    rw [← q.kernel_projection hn]
    infer_instance
  intro R _ _ J g _ _ _ _ hu
  apply (q.injection_closed h.closed).factor
  rw [← q.kernel_projection hn,MonoidHom.mem_ker]
  exact fixed_torus hu ((q.projection hn).comp g) J.generic

end PhaseTwo.UpperField
