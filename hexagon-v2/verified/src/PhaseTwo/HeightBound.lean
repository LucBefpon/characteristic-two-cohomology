import PhaseTwo.HeightOdd
import CharTwo.SymbolContraction
import CharTwo.Height

/-! # Detecting the weight bound by odd torsion -/
namespace PhaseTwo.HeightField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Geometric
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000

open CharTwo.Lattice
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {T : Type} [CommRing T] [Algebra L T] [Algebra K T] [IsScalarTower K L T]
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : (G.extendField L).Flag} (d : F.Data)

variable [CharP L 2] [IsAlgClosed L]
  {M : Type} [AddCommGroup M] [Module L M] (V : (G.extendField L).Representation M)
  {m i : ℤ}

theorem bound_of_torsion {x : M} (hi : i ≤ m)
    (he : ∀ t : Lˣ, Torsion t → V.onPoints (toral d t) x = (↑(t^i) : L) • x) :
    (d.split V).Bound m x := by
  intro a ha
  change m < d.height a at ha
  obtain ⟨t,ht,hne⟩ := odd_powers (K := L) _ (sub_ne_zero.mpr (hi.trans_lt ha).ne)
  have hh := Flag.cocharacter_proj d (d.split V) d.twiceRho t a x
  change (d.split V).proj a (V.onPoints (toral d t) x) =
    (↑(t ^ d.height a) : L) • (d.split V).proj a x at hh
  rw [he t ht,map_smul] at hh
  by_contra hnx
  have ee : t^i = t^d.height a := Units.ext (smul_left_injective L hnx hh)
  exact hne (by rw [zpow_sub,ee,mul_inv_cancel])

omit [CharP L 2] [Algebra K T] [IsScalarTower K L T] in
def low (m : ℤ) : Submodule T (T ⊗[L] M) where
  carrier := {z | ∀ u : T →ₗ[L] L, (d.split V).Bound m (slice u z)}
  zero_mem' := by
    intro u a _
    rw [map_zero,map_zero]
  add_mem' := by
    intro x y hx hy u a ha
    rw [map_add,map_add,hx u a ha,hy u a ha,zero_add]
  smul_mem' := by
    intro t x hx u
    have hs : slice u (t • x) = slice (u.comp (Algebra.lmul L T t)) x := by
      clear hx
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => rw [smul_add,map_add,hx,hy,map_add]
      | tmul r y =>
        rw [TensorProduct.smul_tmul',smul_eq_mul,slice_tmul,slice_tmul]
        rfl
    rw [hs]
    exact hx _

omit [Algebra K T] [IsScalarTower K L T] in
theorem low_of_torsion {z : T ⊗[L] M} (hi : i ≤ m)
    (he : ∀ t : Lˣ, Torsion t → V.onTest T (base T (toral d t)) z =
      algebraMap L T (↑(t^i) : L) • z) :
    z ∈ low d V m := by
  intro u
  apply bound_of_torsion d V hi
  intro t ht
  rw [← V.onTest_base_slice,he t ht,IsScalarTower.algebraMap_smul T,map_smul]

end
end PhaseTwo.HeightField
