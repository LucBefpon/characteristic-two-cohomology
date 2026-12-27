import PhaseTwo.SquarePairRoots

/-! # The natural bijection on perfect test algebras -/
namespace PhaseTwo.SquarePair
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Extension.TangentAndRees
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} (red : G.Reductive)
variable {R : Type} [CommRing R] [Algebra K R] [IsReduced R] [PerfectRing R 2]

theorem group_perfect (x : G.Cone →ₐ[K] R) : ∃! y, Paired red x y :=
  (group_exists red x).mpr fun b => PerfectRing.bijective_frobenius.surjective (x (forward red b))

theorem cone_perfect (y : G.Involutions →ₐ[K] R) : ∃! x, Paired red x y :=
  (cone_exists red y).mpr fun a => PerfectRing.bijective_frobenius.surjective (y (backward red a))

def points (R : Type) [CommRing R] [Algebra K R] [IsReduced R] [PerfectRing R 2] :
    (G.Cone →ₐ[K] R) ≃ (G.Involutions →ₐ[K] R) where
  toFun x := (group_perfect red x).exists.choose
  invFun y := (cone_perfect red y).exists.choose
  left_inv x :=
    (cone_perfect red _).unique (cone_perfect red _).exists.choose_spec
      (group_perfect red x).exists.choose_spec
  right_inv y :=
    (group_perfect red _).unique (group_perfect red _).exists.choose_spec
      (cone_perfect red y).exists.choose_spec

theorem paired (x : G.Cone →ₐ[K] R) : Paired red x (points red R x) :=
  (group_perfect red x).exists.choose_spec

theorem paired_symm (y : G.Involutions →ₐ[K] R) : Paired red ((points red R).symm y) y :=
  (cone_perfect red y).exists.choose_spec

theorem points_iff (x : G.Cone →ₐ[K] R) (y : G.Involutions →ₐ[K] R) :
    points red R x = y ↔ Paired red x y :=
  ⟨fun h => h ▸ paired red x,(paired red x).right⟩

theorem natural {S : Type} [CommRing S] [Algebra K S] [IsReduced S] [PerfectRing S 2]
    (u : R →ₐ[K] S) (x : G.Cone →ₐ[K] R) :
    points red S (u.comp x) = u.comp (points red R x) :=
  (points_iff red _ _).mpr ((paired red x).map u)

theorem natural_symm {S : Type} [CommRing S] [Algebra K S] [IsReduced S] [PerfectRing S 2]
    (u : R →ₐ[K] S) (y : G.Involutions →ₐ[K] R) :
    (points red S).symm (u.comp y) = u.comp ((points red R).symm y) :=
  (paired_symm red _).left ((paired_symm red y).map u)

end
end PhaseTwo.SquarePair
