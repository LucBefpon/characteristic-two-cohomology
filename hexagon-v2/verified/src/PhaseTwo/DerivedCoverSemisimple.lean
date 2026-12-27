import PhaseTwo.DerivedCoverSemisimpleDef

/-!
# Semisimplicity of the derived group and its covers over every ground field
-/
namespace PhaseTwo.DerivedCover
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A I : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A}

open _root_.PhaseTwo.Rep

variable {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {Y : AffineGroup K B} {Z : AffineGroup K C}

open scoped TensorProduct
open Algebra.TensorProduct
variable [CharP K 2] [Algebra.FiniteType K A]

/-- Perfectness is tested on geometric points. This avoids assuming
density, or generation by commutators, over the ground field. -/
theorem semisimple_iff (red : G.Reductive) :
    Semisimple G ↔
      _root_.commutator ((G.extendField (AlgebraicClosure K)).Point (AlgebraicClosure K)) = ⊤ :=
  ⟨fun h => (h.extendField (AlgebraicClosure K)).perfect,
    fun hp => Semisimple.descend (semisimple_of_perfect (red.extendField _) hp)⟩

theorem commutator_semisimple (red : G.Reductive) : Semisimple (Commutator.group red) := by
  let L := AlgebraicClosure K
  let := Commutator.finite red
  apply (semisimple_iff (Commutator.reductive red)).mpr
  obtain ⟨e,_⟩ := Commutator.geometric L red
  exact perfect_quotient _ (Commutator.iso_points e L).surjective
    (hull_perfect (red.extendField L))

theorem Semisimple.center_exponent (h : Semisimple G) :
    ∃ n : ℕ, 0 < n ∧ ∀ (R : Type) [CommRing R] [Algebra K R]
      (x : G.Point R), x ∈ SchemeCenter.points G R → x ^ n = 1 := by
  let L := AlgebraicClosure K
  have h' := h.extendField L
  obtain ⟨n,hn,hb⟩ := center_bound h'.reductive h'.perfect
  refine ⟨n,hn,?_⟩
  intro R _ _ x hx
  let S := L ⊗[K] R
  let y := Commutator.extendPoint L x
  have hy : y ∈ Subgroup.center ((G.extendField L).Point S) :=
    SchemeCenter.image_center (G.restrictPoint L S).symm (hx S includeRight)
  have he := congrArg (G.restrictPoint L S) (hb S y hy).1
  have hy' : G.restrictPoint L S y = Point.extend (includeRight : R →ₐ[K] S) x :=
    (G.restrictPoint L S).apply_symm_apply _
  rw [map_pow,map_one,hy',← map_pow,
    ← map_one (Point.extend (G := G) (includeRight : R →ₐ[K] S))] at he
  exact Point.ext (AlgHom.ext fun a => extension_injective L R (congrArg (fun v => v.eval a) he))

variable [Algebra.FiniteType K B]

theorem semisimple_isogeny_iff (red : G.Reductive) (redY : Y.Reductive)
    {π : Y.Hom G} (h : CentralIsogeny π) : Semisimple Y ↔ Semisimple G := by
  let L := AlgebraicClosure K
  have he := (centralIsogeny_extension_iff L π).mpr h
  rw [semisimple_iff red,semisimple_iff redY]
  exact ⟨perfect_quotient _ he.point_surjective,isogeny_perfect (redY.extendField L) he⟩

theorem cover_semisimple (red : G.Reductive) {π : Y.Hom (Commutator.group red)}
    (redY : Y.Reductive) (h : CentralIsogeny π) : Semisimple Y := by
  let := Commutator.finite red
  exact (semisimple_isogeny_iff (Commutator.reductive red) redY h).mpr
    (commutator_semisimple red)

theorem SchemeCover.semisimple (red : G.Reductive) {π : Y.Hom (Commutator.group red)}
    (h : SchemeCover π) : Semisimple Y :=
  cover_semisimple red h.reductive h.isogeny

end
end PhaseTwo.DerivedCover

