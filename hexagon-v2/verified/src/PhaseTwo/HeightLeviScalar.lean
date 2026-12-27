import PhaseTwo.HeightLeviWeight
import PhaseTwo.HeightClosed
import CharTwo.BarScalarNatural
import CharTwo.ActionPullback

/-! # Scalar extension and the height bound on geometric Levi images -/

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

/-- A coefficient identity gives the pointwise action formula needed for
the representation-level weight estimate. -/
theorem over_points (hπ : Y.Over X ι π) (g : H.Point K) (x : R) :
    Y.rep.onPoints g (π x) = π (X.rep.onPoints (ι.point g) x) := by
  have he : ι.dual (H.pointDual g) = G.pointDual (ι.point g) := by
    apply Dual.ext
    intro b
    exact (Hom.point_eval ι g b).symm
  have h := AlgebraAction.over_action.mp hπ (H.pointDual g) x
  rw [he] at h
  exact h

theorem over_scalar (L : Type) [Field L] [Algebra K L] (hπ : Y.Over X ι π) :
    (action L Y).Over (action L X) (ι.scalarExtension L)
      (Algebra.TensorProduct.map (AlgHom.id L L) π) := by
  apply AlgebraAction.over_tensor.mpr
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul c x =>
    rw [← Scalar.smul_one,map_smul,map_smul,map_smul,map_smul,
      Algebra.TensorProduct.map_tmul,AlgHom.id_apply]
    change c • rho L Y ((1 : L) ⊗ₜ[K] π x) =
      c • Algebra.TensorProduct.map _ _ (rho L X ((1 : L) ⊗ₜ[K] x))
    rw [rho_one,rho_one,AlgebraAction.over_tensor.mp hπ]
    generalize X.ρ x = t
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add,smul_add,ha,hb]
    | tmul a b =>
      rw [Algebra.TensorProduct.map_tmul,Scalar.tensor_tmul,Scalar.tensor_tmul,
        Algebra.TensorProduct.map_tmul,Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply,Hom.scalarExtension_pull]


variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

/-- Over an algebraically closed field a flag of H can be fixed before
choosing a matching ambient torus and positive system. -/
theorem geometric (redH : H.Reductive) (redG : G.Reductive) (hι : IsLevi ι)
    (hπ : Y.Over X ι π) (d : F.Data) (m : ℤ) :
    ((height redG X).space m).map π.toLinearMap ≤ d.W Y.rep m := by
  obtain ⟨P,e,h⟩ := common_torus redH redG ι hι F
  obtain ⟨u⟩ := P.data_exists redG
  rw [height_closed redG X u]
  exact image_le (f := π.toLinearMap) (over_points hπ) redH redG hι.1 h d u m

theorem map_W (redH : H.Reductive) (redG : G.Reductive) (hι : IsLevi ι)
    (hπ : Y.Over X ι π) (d : F.Data) (u : P.Data) (m : ℤ) :
    (u.W X.rep m).map π.toLinearMap ≤ d.W Y.rep m := by
  rw [← height_closed redG X u]
  exact geometric redH redG hι hπ d m

end
end PhaseTwo.HeightLevi
