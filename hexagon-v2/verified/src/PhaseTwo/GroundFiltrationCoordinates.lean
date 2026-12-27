import PhaseTwo.GroundFiltrationEntry

/-! # A finite, rational family of inverse coefficients for each weight -/

namespace PhaseTwo.GroundFiltration
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 540000
variable {K A B M L : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [AddCommGroup M] [Module K M]
    {G : AffineGroup K A} {H : AffineGroup K B} [Field L] [Algebra K L]
    (V : G.Representation M) (σ : H.Hom G) (u : M →ₗ[K] K)


open Module

def retract (P : Submodule K M) : M →ₗ[K] P :=
  (P.subtype.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr P.injective_subtype)).choose

theorem retract_val (P : Submodule K M) (x : P) : retract P x.val = x :=
  LinearMap.congr_fun
    (P.subtype.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr P.injective_subtype)).choose_spec x

def coordinate (P : Submodule K M) [Module.Finite K P] (i : Fin (finrank K P)) :
    M →ₗ[K] K := ((finBasis K P).coord i).comp (retract P)

theorem expand_functional (π : M →ₗ[K] M) [Module.Finite K π.range] :
    u.comp π = ∑ i, u (finBasis K π.range i).val • ((coordinate π.range i).comp π) := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.sum_apply]
  let y := π.rangeRestrict x
  let b := finBasis K π.range
  have he := congrArg (u.comp π.range.subtype) (b.sum_repr y)
  rw [map_sum] at he
  refine he.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]
  change u (b i).val * b.repr y i = u (b i).val * b.repr (retract π.range y.val) i
  rw [retract_val]

def inverseFunctional (x : M) : (M →ₗ[K] K) →ₗ[K] A where
  toFun u := V.inverseCoeff u x
  map_add' u v := by
    change G.σ (CharTwo.slice (u+v) (V.coact x)) =
      G.σ (CharTwo.slice u (V.coact x)) + G.σ (CharTwo.slice v (V.coact x))
    rw [← map_add]
    apply congrArg G.σ
    generalize V.coact x = t
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,map_add,hx,hy,add_add_add_comm]
    | tmul x a => rw [slice_tmul,slice_tmul,slice_tmul,LinearMap.add_apply,add_smul]
  map_smul' c u := by
    change G.σ (CharTwo.slice (c • u) (V.coact x)) = c • G.σ (CharTwo.slice u (V.coact x))
    rw [← map_smul]
    apply congrArg G.σ
    generalize V.coact x = t
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,hx,hy,smul_add]
    | tmul x a => rw [slice_tmul,slice_tmul,LinearMap.smul_apply,smul_assoc]

theorem inverse_zero (π : M →ₗ[K] M) [Module.Finite K π.range] {x : M}
    (hz : ∀ i, V.inverseCoeff ((coordinate π.range i).comp π) x = 0) :
    V.inverseCoeff (u.comp π) x = 0 := by
  change inverseFunctional V x (u.comp π) = _
  rw [expand_functional,map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul]
  exact (congrArg (_ • ·) (hz i)).trans (smul_zero _)

end
end PhaseTwo.GroundFiltration
