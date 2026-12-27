import PhaseTwo.HeightLeviScalar
import CharTwo.IncreasingMap
import CharTwo.RationalPullback

/-! # Intrinsic height under restriction over an arbitrary field -/

namespace PhaseTwo.HeightLevi
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AstraSprint.Levi
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {H : AffineGroup K A} {G : AffineGroup K B} {F : H.Flag} {P : G.Flag}
    {ι : H.Hom G} {e : F.P ≃ₗ[ℤ] P.P}

open scoped TensorProduct
open HeightField
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {X : G.AlgebraAction R} {Y : H.AlgebraAction S} {π : R →ₐ[K] S}

variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

/-- Height is nonincreasing for an equivariant algebra map over a
geometric Levi inclusion, over every field of characteristic two. -/
theorem map (redH : H.Reductive) (redG : G.Reductive)
    (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K)))
    (hπ : Y.Over X ι π) (m : ℤ) {x : R} (hx : x ∈ (height redG X).space m) :
    π x ∈ (height redH Y).space m := by
  let L := AlgebraicClosure K
  obtain ⟨D⟩ := flag_existence L _ (redH.extendField L)
  obtain ⟨d⟩ := D.data_exists (redH.extendField L)
  have h := geometric (redH.extendField L) (redG.extendField L) hι (over_scalar L hπ) d m
  apply (mem_height (Scalar.Extends.original K L S) (action_scalar L Y) d redH m _).mpr
  apply h
  refine ⟨_,(height_original (Scalar.Extends.original K L R)
    (action_scalar L X) redG m x).mpr hx,?_⟩
  exact Algebra.TensorProduct.map_tmul (AlgHom.id L L) π 1 x

theorem preserves (redH : H.Reductive) (redG : G.Reductive)
    (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K)))
    (hπ : Y.Over X ι π) :
    (height redG X).Preserves (height redH Y) π :=
  fun m _ => map redH redG hι hπ m

theorem pullExt (redH : H.Reductive) (redG : G.Reductive)
    (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K))) :
    (height redG G.extAction).Preserves (height redH H.extAction) ι.pullExt :=
  preserves redH redG hι ι.ext_over

theorem pullH (redH : H.Reductive) (redG : G.Reductive)
    (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K))) :
    (height redG G.cupAction).Preserves (height redH H.cupAction) ι.pullH :=
  preserves redH redG hι ι.cup_over

theorem pullT (redH : H.Reductive) (redG : G.Reductive)
    (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K))) :
    (height redG G.tateAction).Preserves (height redH H.tateAction) ι.pullT :=
  preserves redH redG hι ι.tate_over

end
end PhaseTwo.HeightLevi
