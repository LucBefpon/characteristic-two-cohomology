import PhaseTwo.HeightImageGeometric
import PhaseTwo.HeightSplittingField
import PhaseTwo.FrobeniusActionLayers

/-! # Testing membership after scalar extension and untwisting -/

namespace PhaseTwo.HeightImage
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AstraSprint.Levi CharTwo.AffineGroup.Flag.Data
open _root_.PhaseTwo.HeightLevi
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {H : AffineGroup K A} {G : AffineGroup K B} {F : H.Flag} {P : G.Flag}
    {ι : H.Hom G} {e : F.P ≃ₗ[ℤ] P.P}

open HeightGraded HeightField FrobeniusAction

variable {L : Type} [Field L] [Algebra K L]
    {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {C D : Type} [CommRing C] [Algebra L C] [CommRing D] [Algebra L D]
    {V : Increasing K R} {W : Increasing K S} {M : Increasing L C} {N : Increasing L D}
    {f : R →ₐ[K] S} {g : C →ₐ[L] D} {j : R →+* C} {k : S →+* D}

theorem scalar_range (a : Base V M j) (b : Base W N k)
    (he : ∀ x, g (j x) = k (f x)) (p : V.Preserves W f) (q : M.Preserves N g) (z : W.Gr) :
    z ∈ p.grMap.range ↔ b.theta z ∈ q.grMap.range := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨a.theta x,a.theta_natural b he p q x⟩
  rintro ⟨x,hx⟩
  exact a.extends_theta.range_descend b.extends_theta p.grMap q.grMap (a.theta_natural b he p q) hx

variable [CharP L 2] {U : Increasing L (Untwist L C)} {T : Increasing L (Untwist L D)}

theorem untwist_range (hu : ∀ m, U.space m = Untwist.sub (M.space m))
    (ht : ∀ m, T.space m = Untwist.sub (N.space m)) (p : M.Preserves N g)
    (q : U.Preserves T (Untwist.extend g)) (z : N.Gr) :
    z ∈ p.grMap.range ↔ grEquiv ht (Untwist.of L _ z) ∈ q.grMap.range := by
  have he (x) : grEquiv ht (Untwist.of L _ (p.grMap x)) =
      q.grMap (grEquiv hu (Untwist.of L _ x)) := grEquiv_natural hu ht p q (Untwist.of L _ x)
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,(he x).symm⟩
  rintro ⟨x,hx⟩
  obtain ⟨y,rfl⟩ := (grEquiv hu).surjective x
  obtain ⟨y,rfl⟩ := (Untwist.of L M.Gr).surjective y
  exact ⟨y,(Untwist.of L N.Gr).injective ((grEquiv ht).injective ((he y).trans hx))⟩

theorem compare_range (a : Base V M j) (b : Base W N k)
    (he : ∀ x, g (j x) = k (f x)) (p : V.Preserves W f)
    (hu : ∀ m, U.space m = Untwist.sub (M.space m))
    (ht : ∀ m, T.space m = Untwist.sub (N.space m)) (q : U.Preserves T (Untwist.extend g))
    (z : W.Gr) :
    z ∈ p.grMap.range ↔ grEquiv ht (Untwist.of L _ (b.theta z)) ∈ q.grMap.range := by
  have hp := (a.filtered_iff b he).mp p
  exact (scalar_range a b he p hp z).trans (untwist_range hu ht hp q _)


end
end PhaseTwo.HeightImage
