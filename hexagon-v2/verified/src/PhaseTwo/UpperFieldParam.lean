import PhaseTwo.UpperFieldIntrinsic

/-! # An ordinary split torus homomorphism as a natural tuple of units -/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 590000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {H : AffineGroup K B}
    {r : ℕ} {σ : K ≃+* K}
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]

theorem eval_extend (f : R →ₐ[K] S) (t : Fin r → Rˣ) :
    Point.extend f (⟨SplitMap.eval K t⟩ : (splitTorus K r).Point R) =
      ⟨SplitMap.eval K (fun i => Units.map f.toRingHom.toMonoidHom (t i))⟩ := by
  apply Point.ext
  let p := f.comp (SplitMap.eval K t)
  have he : SplitMap.tuple p = fun i => Units.map f.toRingHom.toMonoidHom (t i) := by
    funext i
    exact congrArg (Units.map f.toRingHom.toMonoidHom)
      (congrFun (SplitMap.tuple_eval (K := K) t) i)
  exact (SplitMap.eval_tuple p).symm.trans (congrArg (SplitMap.eval K) he)

def asSplit (f : (splitTorus K r).Hom G) : G.SplitMap r where
  hom S _ _ := f.point.comp ((torusCoordinates K r).points S).symm.toMonoidHom
  natural := fun u t => congrArg f.point (eval_extend u t)

theorem asSplit_point (f : (splitTorus K r).Hom G) (t : Fin r → Rˣ) :
    (asSplit f).hom R t = f.point ⟨SplitMap.eval K t⟩ := rfl

theorem split_eval (f : G.SplitMap r) (p : (splitTorus K r).Point R) :
    (⟨p.eval.comp f.pull⟩ : G.Point R) = f.hom R (SplitMap.tuple p.eval) := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  rw [f.hom_eval,SplitMap.eval_tuple]
  rfl

def ofSplit (f : G.SplitMap r) : (splitTorus K r).Hom G where
  pull := f.pull
  product := by
    intro U _ _ p q
    rw [split_eval,split_eval,split_eval,← map_mul]
    exact congrArg (f.hom U) (map_mul ((torusCoordinates K r).points U) p q)

theorem ofSplit_point (f : G.SplitMap r) (t : Fin r → Rˣ) :
    (ofSplit f).point ⟨SplitMap.eval K t⟩ = f.hom R t :=
  (split_eval f _).trans (congrArg (f.hom R) (SplitMap.tuple_eval t))

end PhaseTwo.UpperField
