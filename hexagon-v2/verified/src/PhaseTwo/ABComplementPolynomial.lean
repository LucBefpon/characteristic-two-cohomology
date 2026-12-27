import PhaseTwo.ABComplementRay

/-! # The universal test for a polynomial path on the punctured line -/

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


variable {U : Type} [CommRing U] [Algebra K U]

def atValue (f : R →ₐ[K] S) (s : S) : R[X] →ₐ[K] S :=
  eval₂AlgHom f s (fun _ => Commute.all _ _)

theorem value_C (f : R →ₐ[K] S) (s : S) (r : R) : atValue f s (C r) = f r :=
  eval₂_C _ _

theorem value_X (f : R →ₐ[K] S) (s : S) : atValue f s X = s := eval₂_X _ _

theorem value_eval (p : R[X]) (s : R) : atValue (AlgHom.id K R) s p = p.eval s := rfl

theorem value_congr (p : R[X] →ₐ[K] S) (f : R →ₐ[K] S) (s : S)
    (h : ∀ r, p (C r) = f r) (e : p X = s) : p = atValue f s := by
  apply Polynomial.algHom_ext'
  · apply AlgHom.ext
    intro r
    exact (h r).trans (value_C f s r).symm
  · exact e.trans (value_X f s).symm

theorem value_comp (f : R →ₐ[K] S) (g : S →ₐ[K] U) (s : S) :
    g.comp (atValue f s) = atValue (g.comp f) (g s) := by
  apply value_congr
  · intro r
    rw [AlgHom.comp_apply,value_C,AlgHom.comp_apply]
  rw [AlgHom.comp_apply,value_X]

theorem value_extend {p : G.Point R[X]} (f : R →ₐ[K] S) (g : S →ₐ[K] U) (s : S) :
    Point.extend g (Point.extend (atValue f s) p) =
      Point.extend (atValue (g.comp f) (g s)) p := by
  rw [← value_comp]
  rfl

/-- Evaluation on the universal invertible value is injective over
every coefficient ring, including rings with nilpotents. -/
theorem path_ext {p q : G.Point R[X]} (h : ∀ {S : Type} [CommRing S] [Algebra K S]
    (f : R →ₐ[K] S) (s : Sˣ), Point.extend (atValue f s) p = Point.extend (atValue f s) q) :
    p = q := by
  let U := Localization.Away (X : R[X])
  let e : R[X] →ₐ[K] U := IsScalarTower.toAlgHom _ _ _
  let f : R →ₐ[K] U := e.comp CAlgHom
  have he : IsUnit (e X) := IsLocalization.Away.algebraMap_isUnit _
  have hz : e = atValue f he.unit := value_congr _ _ _ (fun _ => rfl) rfl
  have hi : Function.Injective e := IsLocalization.injective U
    (Submonoid.powers_le.mpr (Polynomial.X_mem_nonZeroDivisors (R := R)))
  have hp := h f he.unit
  rw [← hz] at hp
  exact Point.ext (AlgHom.ext fun a => hi (congrArg (fun g => g.eval a) hp))

end
end PhaseTwo.ABComplement
