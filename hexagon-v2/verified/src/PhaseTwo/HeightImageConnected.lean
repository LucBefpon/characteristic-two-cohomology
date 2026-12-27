import PhaseTwo.HeightImageRead

/-! # Height zero in a ground algebra with geometric Cartan comparison -/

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

variable {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {R C : Type} [CommRing R] [Algebra K R] [CommRing C] [Algebra L C]
    {U : Increasing K R} {V : Increasing L C} {j : R →+* C}
    {B' : Type} [CommRing B'] [Algebra L B'] {G' : AffineGroup L B'}
    {P' : G'.Flag} {d : P'.Data} {X : G'.AlgebraAction (Untwist L C)}
    (b : Base U V j) (h : ∀ m, (d.heightFiltration X).space m = Untwist.sub (V.space m))
    (E : d.HeightIso X)

theorem read_grade (m : ℤ) (z : U.Gr) :
    read b h E z ∈ d.cartanPiece d.height m ↔ z ∈ U.grade m := by
  change E.equiv (grEquiv h (Untwist.of L _ (b.theta z))) ∈ _ ↔ _
  rw [E.height,grEquiv_grade]
  exact b.grade_iff m z

theorem read_constant {z : U.Gr} {c : L} (hz : read b h E z = algebraMap L d.Cartan c) :
    z ∈ (⊥ : Subalgebra K U.Gr) := by
  change E.equiv (grEquiv h (Untwist.of L _ (b.theta z))) = _ at hz
  have hs : b.theta z = algebraMap L V.Gr (c^2) := by
    apply (Untwist.of L V.Gr).injective
    rw [← Untwist.algebraMap_eq]
    apply (grEquiv h).injective
    apply E.equiv.injective
    rw [hz,AlgEquiv.commutes,AlgEquiv.commutes]
  exact (Scalar.Extends.field K L).range_descend b.extends_theta
    (Algebra.ofId K U.Gr) (Algebra.ofId L V.Gr)
    (fun a => (b.extends_theta.scalar a).symm) (x := c^2) hs.symm

include b h E in
theorem connected [Algebra.FiniteType L B'] (red : G'.Reductive)
    {z : U.Gr} (hz : z ∈ U.grade 0) : z ∈ (⊥ : Subalgebra K U.Gr) := by
  let := d.cartan_domain red
  obtain ⟨c,hc⟩ := (d.orderSectionData red).expansion.height_connected
    ((d.ext_character red).finite_sections 0) (read b h E z) ((read_grade b h E 0 z).mpr hz)
  exact read_constant b h E hc.symm

theorem range_bot {S : Type} [CommRing S] [Algebra K S] {W : Increasing K S} {f : S →ₐ[K] R}
    (p : W.Preserves U f) (hp : OnlyZero p)
    (hz : ∀ z ∈ U.grade 0, z ∈ (⊥ : Subalgebra K U.Gr)) : p.grMap.range = ⊥ := by
  apply bot_unique
  intro x hx
  obtain ⟨y,hy,rfl⟩ := (range_zero hp).le hx
  exact hz _ (p.grMap_grade hy)


end
end PhaseTwo.HeightImage
