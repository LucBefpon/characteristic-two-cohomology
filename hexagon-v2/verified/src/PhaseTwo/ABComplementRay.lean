import PhaseTwo.ABComplementParameters

/-! # The cocharacter as an actual morphism of group schemes -/

namespace PhaseTwo.ABComplement
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open CharTwo.AstraSprint.Levi
open scoped commutatorElement
open Polynomial CharTwo.Lattice Algebra.TensorProduct

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {r : ℕ} {T : G.Torus r} {η : Lattice r} {x y u v : G.Point K}
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {w w' a b : G.Point R}
open PhaseTwo.Rep
variable [Infinite K]


def rayAt (T : G.Torus r) (η : Lattice r) (S : Type) [CommRing S] [Algebra K S] :
    Sˣ →* G.Point S where
  toFun z := T.splitMap.hom S (fun i => z ^ η i)
  map_one' := by
    rw [show (fun i => (1 : Sˣ)^η i) = 1 from funext fun _ => one_zpow _,map_one]
  map_mul' z w := by
    rw [← map_mul]
    exact congrArg (T.splitMap.hom S) (funext fun i => mul_zpow _ _ _)

def line (T : G.Torus r) (η : Lattice r) : G.SplitMap 1 where
  hom S _ _ := (rayAt T η S).comp (Pi.evalMonoidHom _ 0)
  natural := by
    intro R S _ _ _ _ f p
    change Point.extend f (T.splitMap.hom R (fun i => p 0 ^ η i)) =
      T.splitMap.hom S (fun i => (Units.map f.toRingHom.toMonoidHom (p 0)) ^ η i)
    rw [T.splitMap.natural]
    exact congrArg (T.splitMap.hom S) (funext fun i => map_zpow _ _ _)

theorem line_eval (T : G.Torus r) (η : Lattice r) (p : (splitTorus K 1).Point S) :
    (⟨p.eval.comp (line T η).pull⟩ : G.Point S) = (line T η).hom S (SplitMap.tuple p.eval) := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  rw [(line T η).hom_eval,SplitMap.eval_tuple]
  rfl

def ray (T : G.Torus r) (η : Lattice r) : (splitTorus K 1).Hom G where
  pull := (line T η).pull
  product := by
    intro S _ _ p q
    rw [line_eval,line_eval,line_eval,← map_mul]
    exact congrArg ((line T η).hom S) (map_mul ((torusCoordinates K 1).points S) p q)

theorem ray_eval (T : G.Torus r) (η : Lattice r) (p : (splitTorus K 1).Point S) :
    (ray T η).point p = rayAt T η S (SplitMap.tuple p.eval 0) := line_eval T η p

theorem ray_eval_unit (T : G.Torus r) (η : Lattice r) (z : Sˣ) :
    (ray T η).point (⟨SplitMap.eval K (fun _ => z)⟩ : (splitTorus K 1).Point S) =
      rayAt T η S z := by
  rw [ray_eval]
  exact congrArg (rayAt T η S) (congrFun (SplitMap.tuple_eval (K := K) (fun _ : Fin 1 => z)) 0)

theorem ray_ground (T : G.Torus r) (η : Lattice r) (z : Kˣ) :
    rayAt T η K z = loop T η z := by
  change T.splitMap.hom K (cocharacter η z) = _
  rw [T.splitMap_ground]
  rfl

theorem ray_natural (T : G.Torus r) (η : Lattice r) (f : R →ₐ[K] S) (z : Rˣ) :
    Point.extend f (rayAt T η R z) =
      rayAt T η S (Units.map f.toRingHom.toMonoidHom z) :=
  (line T η).natural f (fun _ => z)

end
end PhaseTwo.ABComplement
