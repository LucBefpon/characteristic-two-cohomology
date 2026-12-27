import PhaseTwo.ABComplementLifting
import PhaseTwo.ABReviewLevi

/-! # The full scheme centralizer is detected by constant torus points -/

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
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {B : Type} [CommRing B] [Algebra K B] {L : AffineGroup K B} {ι : L.Hom G}
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {w : G.Point R}
open PhaseTwo.Rep


omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem commute_all (hι : L.separating)
    (h : ∀ g : L.Point K, base R (ι.point g) * w = w * base R (ι.point g)) (p : L.Point R) :
    ι.point p * w = w * ι.point p := by
  let y : G.Point (R ⊗[K] B) := ι.point ⟨includeRight⟩
  let z : G.Point (R ⊗[K] B) := Point.extend includeLeft w
  have hy (v : L.Point R) :
      Point.extend (productMap (AlgHom.id K R) v.eval) y = ι.point v :=
    Point.ext (AlgHom.ext fun a => product_right _ _ (ι.pull a))
  have hz (v : L.Point R) :
      Point.extend (productMap (AlgHom.id K R) v.eval) z = w :=
    Point.ext (AlgHom.ext fun a => product_left _ _ (w.eval a))
  have he : y * z = z * y := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    apply hι.specialize_ext
    intro g
    have hg : Point.extend (productMap (AlgHom.id K R) (base R g).eval) (y*z) =
        Point.extend (productMap (AlgHom.id K R) (base R g).eval) (z*y) := by
      rw [map_mul,map_mul,hy,hz]
      exact h g
    exact congrArg (fun u => u.eval a) hg
  have ht := congrArg (Point.extend (productMap (AlgHom.id K R) p.eval)) he
  rwa [map_mul,map_mul,hy,hz] at ht

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem scheme_test (hι : L.separating) :
    ABReview.Centralizes ι w ↔ ∀ g : L.Point K, base R (ι.point g) * w = w * base R (ι.point g) := by
  constructor
  · exact fun h g => h (AlgHom.id K R) (base R g)
  intro h S _ _ f p
  apply commute_all hι _ p
  intro g
  simpa only [map_mul,extend_base] using congrArg (Point.extend f) (h g)

end
end PhaseTwo.ABComplement
