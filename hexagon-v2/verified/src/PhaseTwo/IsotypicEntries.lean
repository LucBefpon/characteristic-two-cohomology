import PhaseTwo.IsotypicCorner
import PhaseTwo.IsotypicProjector

/-! # Faithful matrix coordinates for an isotypic corner -/

namespace PhaseTwo.Isotypic
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 590000
variable {E B N I : Type} [Field E] [CommRing B] [Algebra E B] [AddCommGroup N] [Module E N]
    {J : AffineGroup E B} {W : J.Representation N}
variable {U : I → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module E (U i)] {n : I → ℕ}
namespace Rows
variable (r : Rows W I U n)
variable [Fintype I] (i : I)

def matrix (x : U i) (u : U i →ₗ[E] E) :
    r.columns.corner i →ₗ[E] (Fin (n i) → Fin (n i) → E) where
  toFun T k l := u (r.read i k (T.val (r.put i l x)))
  map_add' T S := by
    funext k l
    rw [Submodule.coe_add,LinearMap.add_apply,map_add,map_add]
    rfl
  map_smul' c T := by
    funext k l
    rw [Submodule.coe_smul_of_tower,LinearMap.smul_apply,map_smul,map_smul]
    rfl

theorem matrix_apply (x : U i) (u : U i →ₗ[E] E) (T : r.columns.corner i)
    (k l : Fin (n i)) :
    r.matrix i x u T k l = u (r.read i k (T.val (r.put i l x))) := rfl

theorem matrix_entry (x : U i) (u : U i →ₗ[E] E) (hu : u x = 1)
    (T : r.columns.corner i) (k l : Fin (n i)) (y : U i) :
    r.read i k (T.val (r.put i l y)) = r.matrix i x u T k l • y := by
  obtain ⟨c,hc⟩ := r.scalar i _ (r.hom T.property.1 i i k l)
  have he (z : U i) : r.read i k (T.val (r.put i l z)) = c • z := LinearMap.congr_fun hc z
  rw [he,r.matrix_apply,he,map_smul,hu,smul_eq_mul,mul_one]

theorem matrix_injective (x : U i) (u : U i →ₗ[E] E) (hu : u x = 1) :
    Function.Injective (r.matrix i x u) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro T hT
  apply Subtype.ext
  apply LinearMap.ext
  intro z
  have hz : T.val (r.row i z) = T.val z := LinearMap.congr_fun T.property.2 z
  change T.val z = 0
  rw [← hz,← r.row_sum,map_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  apply r.ext
  intro j k
  rw [map_zero]
  by_cases hj : j = i
  · subst j
    rw [r.matrix_entry i x u hu,hT,Pi.zero_apply,Pi.zero_apply,zero_smul]
  exact r.entry_zero T.property.1 hj _ _ _

end Rows
end
end PhaseTwo.Isotypic
