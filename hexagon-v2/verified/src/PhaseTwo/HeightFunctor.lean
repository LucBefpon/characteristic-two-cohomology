import PhaseTwo.HeightClosed
import CharTwo.IncreasingMap

/-! # Functoriality for linear maps of algebra representations -/
namespace PhaseTwo.HeightField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Geometric
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
  {G : AffineGroup K A} {X : G.AlgebraAction R}

variable {B : Type} [CommRing B] [Algebra K B] {Y : G.AlgebraAction B}
  {v : R →ₗ[K] B}

theorem scalar_points (X : G.AlgebraAction R) {L : Type} [Field L] [Algebra K L]
    (g : (G.extendField L).Point L) (x : L ⊗[K] R) :
    (action L X).rep.onPoints g x = X.rep.onTest L (G.restrictPoint L L g) x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul c x =>
    rw [Representation.onTest_tmul,← Scalar.smul_one,map_smul]
    change c • Bar.FiniteGroup.slice g.eval.toLinearMap (rho L X ((1 : L) ⊗ₜ[K] x)) =
      c • Representation.specialize (G.restrictPoint L L g).eval.toLinearMap (X.ρ x)
    rw [rho_one]
    congr 1
    generalize X.ρ x = t
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add,ha,hb]
    | tmul r a =>
      rw [Scalar.tensor_tmul,Bar.FiniteGroup.slice_simple,Representation.specialize_tmul,
        TensorProduct.smul_tmul',smul_eq_mul,mul_one]
      rfl

theorem scalar_linear (hv : X.rep.Intertwines Y.rep v) {L : Type} [Field L] [Algebra K L]
    (g : (G.extendField L).Point L) (x : L ⊗[K] R) :
    v.baseChange L ((action L X).rep.onPoints g x) =
      (action L Y).rep.onPoints g (v.baseChange L x) := by
  rw [scalar_points,scalar_points]
  exact ((Representation.intertwines_test _ _ _).mp hv L _ x).symm

variable [CharP K 2] [Algebra.FiniteType K A]

theorem map_height (red : G.Reductive) (hv : X.rep.Intertwines Y.rep v)
    {m : ℤ} {x : R} (hx : x ∈ (height red X).space m) :
    v x ∈ (height red Y).space m := by
  let L := AlgebraicClosure K
  obtain ⟨F⟩ := flag_existence L _ (red.extendField L)
  obtain ⟨d⟩ := F.data_exists (red.extendField L)
  rw [mem_height (Scalar.Extends.original K L R) (action_scalar L X) d red] at hx
  rw [mem_height (Scalar.Extends.original K L B) (action_scalar L Y) d red]
  have hh := (d.split (action L X).rep).level_map (d.split (action L Y).rep)
    (v.baseChange L) (scalar_linear hv) (x := (1 : L) ⊗ₜ[K] x) hx
  rw [LinearMap.baseChange_tmul] at hh
  exact hh

theorem reflect_height (red : G.Reductive) (hv : X.rep.Intertwines Y.rep v)
    (hi : Function.Injective v) {m : ℤ} {x : R} :
    v x ∈ (height red Y).space m ↔ x ∈ (height red X).space m := by
  refine ⟨fun hx => ?_,map_height red hv⟩
  let L := AlgebraicClosure K
  obtain ⟨F⟩ := flag_existence L _ (red.extendField L)
  obtain ⟨d⟩ := F.data_exists (red.extendField L)
  rw [mem_height (Scalar.Extends.original K L R) (action_scalar L X) d red]
  rw [mem_height (Scalar.Extends.original K L B) (action_scalar L Y) d red] at hx
  obtain ⟨w,hw⟩ := v.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have ht : Function.Injective (v.baseChange L) := by
    apply Function.LeftInverse.injective (g := w.baseChange L)
    intro z
    change ((w.baseChange L).comp (v.baseChange L)) z = z
    rw [← LinearMap.baseChange_comp,hw,LinearMap.baseChange_id,LinearMap.id_apply]
  intro g a ha
  apply ht
  rw [map_zero,(d.split (action L X).rep).natural (d.split (action L Y).rep) (v.baseChange L)
    (fun p _ => scalar_linear hv p),scalar_linear hv]
  exact hx g a ha

end
end PhaseTwo.HeightField
