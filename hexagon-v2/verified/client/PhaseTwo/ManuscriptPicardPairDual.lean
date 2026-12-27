import PhaseTwo.ManuscriptPicardClassification
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# The perfect pairing of inverse invertible ideals
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {R L : Type} [CommRing R] [Field L] [Algebra R L] [IsFractionRing R L]
    {I J : Submodule R L}

def pairing (h : I * J = 1) : I →ₗ[R] Module.Dual R J where
  toFun x :=
    { toFun := pair h x
      map_add' := fun y z => by
        apply IsFractionRing.injective R L
        rw [map_add,pair_map,pair_map,pair_map,Submodule.coe_add,mul_add]
      map_smul' := fun r y => by
        apply IsFractionRing.injective R L
        rw [RingHom.id_apply,smul_eq_mul,map_mul,pair_map,pair_map,
          Submodule.coe_smul_of_tower,Algebra.smul_def,mul_left_comm] }
  map_add' x z := by
    apply LinearMap.ext
    intro y
    change pair h (x+z) y = pair h x y + pair h z y
    apply IsFractionRing.injective R L
    rw [map_add,pair_map,pair_map,pair_map,Submodule.coe_add,add_mul]
  map_smul' r x := LinearMap.ext fun y => pair_smul h x y r

theorem pairing_bijective (h : I * J = 1) : Function.Bijective (pairing h) := by
  obtain ⟨x,y,hn⟩ := pair_nonzero h (algebraMap R L)
  rw [pair_map] at hn
  have hx := left_ne_zero_of_mul hn
  have hy := right_ne_zero_of_mul hn
  refine ⟨fun a b hab => ?_,fun v => ?_⟩
  · have he : pair h a y = pair h b y := DFunLike.congr_fun hab y
    apply Subtype.ext
    apply mul_right_cancel₀ hy
    rw [← pair_map h, ← pair_map h, he]
  let t := algebraMap R L (v y) / y.val
  have ht (j : J) : t * j.val = algebraMap R L (v j) := by
    have e : pair h x j • y = pair h x y • j := by
      apply Subtype.ext
      simp only [Submodule.coe_smul_of_tower,Algebra.smul_def,pair_map]
      ring
    have he := congrArg v e
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul] at he
    apply mul_right_cancel₀ hy
    apply mul_left_cancel₀ hx
    dsimp only [t]
    rw [mul_right_comm _ j.val,div_mul_cancel₀ _ hy]
    calc
      _ = algebraMap R L (pair h x j * v y) := by rw [map_mul,pair_map]; ring
      _ = algebraMap R L (pair h x y * v j) := by rw [he]
      _ = _ := by rw [map_mul,pair_map]; ring
  have hm : t ∈ I := mem_of_mul_mem h t (fun j => Submodule.mem_one.mpr ⟨_,(ht j).symm⟩)
  refine ⟨⟨t,hm⟩,LinearMap.ext (fun j => ?_)⟩
  change pair h ⟨t,hm⟩ j = v j
  apply IsFractionRing.injective R L
  rw [pair_map]
  exact ht j

def pairedDual (h : I * J = 1) : I ≃ₗ[R] Module.Dual R J :=
  LinearEquiv.ofBijective (pairing h) (pairing_bijective h)

theorem pairing_surj (h : I * J = 1) (v : Module.Dual R I) :
    ∃ j : J, ∀ i : I, pair h i j = v i := by
  obtain ⟨j,hj⟩ := (pairing_bijective ((mul_comm J I).trans h)).2 v
  refine ⟨j,fun i => ?_⟩
  have he : pair ((mul_comm J I).trans h) j i = v i := DFunLike.congr_fun hj i
  apply IsFractionRing.injective R L
  rw [← he,pair_map,pair_map,mul_comm]

end PhaseTwo.ManuscriptPicard
