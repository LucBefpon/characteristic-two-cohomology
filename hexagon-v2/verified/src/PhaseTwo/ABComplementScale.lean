import PhaseTwo.ABComplementPolynomial

/-! # Multiplicative parameters of arbitrary cocharacters -/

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
variable {ρ : (splitTorus K 1).Hom G}


def parameter (K : Type) [Field K] (R : Type) [CommRing R] [Algebra K R] :
    Rˣ →* (splitTorus K 1).Point R where
  toFun z := ⟨SplitMap.eval K (fun _ => z)⟩
  map_one' := map_one ((torusCoordinates K 1).points R).symm
  map_mul' z t := map_mul ((torusCoordinates K 1).points R).symm
    (fun _ => z) (fun _ => t)

theorem parameter_onto (K : Type) [Field K] (R : Type) [CommRing R] [Algebra K R] :
    Function.Surjective (parameter K R) := by
  intro p
  refine ⟨SplitMap.tuple p.eval 0,Point.ext ?_⟩
  have h : (fun _ : Fin 1 => SplitMap.tuple p.eval 0) = SplitMap.tuple p.eval :=
    funext fun i => congrArg _ (Subsingleton.elim _ i)
  exact (congrArg (SplitMap.eval K) h).trans (SplitMap.eval_tuple _)

theorem parameter_extend (f : R →ₐ[K] S) (z : Rˣ) :
    Point.extend f (parameter K R z) = parameter K S (Units.map f.toRingHom.toMonoidHom z) := by
  apply Point.ext
  let p := f.comp (SplitMap.eval K (fun _ : Fin 1 => z))
  have he : SplitMap.tuple p = fun _ => Units.map f.toRingHom.toMonoidHom z := by
    funext i
    have h := congrFun (SplitMap.tuple_eval (K := K) (fun _ : Fin 1 => z)) i
    exact congrArg (Units.map f.toRingHom.toMonoidHom) h
  exact (SplitMap.eval_tuple p).symm.trans (congrArg (SplitMap.eval K) he)

def scale (ρ : (splitTorus K 1).Hom G) (R : Type) [CommRing R] [Algebra K R] :
    Rˣ →* G.Point R := ρ.point.comp (parameter K R)

theorem scale_extend (ρ : (splitTorus K 1).Hom G) (f : R →ₐ[K] S) (z : Rˣ) :
    Point.extend f (scale ρ R z) = scale ρ S (Units.map f.toRingHom.toMonoidHom z) :=
  congrArg ρ.point (parameter_extend f z)

theorem scale_ray [Infinite K] (T : G.Torus r) (η : Lattice r) (z : Kˣ) :
    scale (ray T η) K z = loop T η z := (ray_eval_unit T η z).trans (ray_ground T η z)

theorem centralizes_scale (h : ABReview.Centralizes ρ w) (f : R →ₐ[K] S) (z : Sˣ) :
    scale ρ S z * Point.extend f w = Point.extend f w * scale ρ S z := h f (parameter K S z)

variable [Infinite K]

theorem line_separating (K : Type) [Field K] [Infinite K] : (splitTorus K 1).separating :=
  fun _ _ h => SplitMap.laurent_ext fun t => h ⟨SplitMap.eval K t⟩

theorem centralizes_iff_scale :
    ABReview.Centralizes ρ w ↔ ∀ z : Kˣ,
      base R (scale ρ K z) * w = w * base R (scale ρ K z) := by
  rw [scheme_test (line_separating K)]
  constructor
  · exact fun h z => h (parameter K K z)
  intro h g
  obtain ⟨z,rfl⟩ := parameter_onto K K g
  exact h z

theorem centralizes_ray :
    ABReview.Centralizes (ray T η) w ↔ GroundFixed T η w := by
  rw [centralizes_iff_scale]
  simp only [GroundFixed,scale_ray,eq_comm]

end
end PhaseTwo.ABComplement
