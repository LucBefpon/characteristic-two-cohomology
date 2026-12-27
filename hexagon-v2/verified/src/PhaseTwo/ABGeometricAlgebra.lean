import PhaseTwo.ABGeometricDetect

/-! # Equivariance of algebra maps, absolutely and over a group morphism -/

namespace PhaseTwo.ABGeometric
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A B R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {L : AffineGroup K A} {G : AffineGroup K B} {E : Type} [Field E] [Algebra K E]

/-- Equivariance as a homomorphism of algebras is equivalent to the
intertwining identity over every test algebra, without assumptions on G. -/
theorem equivariant_tests (X : G.AlgebraAction R) (Y : G.AlgebraAction S)
    (f : R →ₐ[K] S) :
    X.Equivariant Y f ↔ X.rep.TestMap Y.rep f.toLinearMap := by
  rw [← Representation.intertwines_test]
  exact AlgebraAction.equivariant_iff

theorem equivariant_iff (sep : (G.extendField E).separating) (X : G.AlgebraAction R)
    (Y : G.AlgebraAction S) (f : R →ₐ[K] S) :
    X.Equivariant Y f ↔ ∀ (g : G.Point E) (x : E ⊗[K] R),
      Y.rep.onTest E g (f.toLinearMap.baseChange E x) =
        f.toLinearMap.baseChange E (X.rep.onTest E g x) :=
  (equivariant_tests X Y f).trans (test_iff sep _ _ _)

theorem specialize_along (ι : L.Hom G) (g : L.Point E) (t : R ⊗[K] B) :
    Representation.specialize g.eval.toLinearMap
      (Algebra.TensorProduct.map (AlgHom.id K R) ι.pull t) =
    Representation.specialize (ι.point g).eval.toLinearMap t := by
  induction t using TensorProduct.inductionOn with
  | tmul r b =>
    rw [Algebra.TensorProduct.map_tmul, Representation.specialize_tmul,
      Representation.specialize_tmul]
    rfl
  | add t u ht hu => rw [map_add, map_add, ht, hu, map_add]

theorem along_test (ι : L.Hom G) (X : G.AlgebraAction R) (g : L.Point E) (x : E ⊗[K] R) :
    (X.alongHom ι).rep.onTest E g x = X.rep.onTest E (ι.point g) x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul c r =>
    rw [Representation.onTest_tmul, Representation.onTest_tmul]
    exact congrArg (c • ·) (specialize_along ι g (X.ρ r))

theorem over_equivariant (ι : L.Hom G) (X : G.AlgebraAction R) (Y : L.AlgebraAction S)
    (f : R →ₐ[K] S) : Y.Over X ι f ↔ (X.alongHom ι).Equivariant Y f := by
  constructor <;> intro h T _ _ p g
  · rw [AlgebraAction.alongHom_point]
    exact h p g
  · rw [← AlgebraAction.alongHom_point]
    exact h p g

theorem over_iff (sep : (L.extendField E).separating)
    (ι : L.Hom G) (X : G.AlgebraAction R) (Y : L.AlgebraAction S) (f : R →ₐ[K] S) :
    Y.Over X ι f ↔ ∀ (g : L.Point E) (x : E ⊗[K] R),
      Y.rep.onTest E g (f.toLinearMap.baseChange E x) =
        f.toLinearMap.baseChange E (X.rep.onTest E (ι.point g) x) := by
  rw [over_equivariant, equivariant_iff sep]
  simp only [along_test]

end
end PhaseTwo.ABGeometric
