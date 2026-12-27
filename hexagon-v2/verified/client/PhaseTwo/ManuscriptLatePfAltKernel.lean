import PhaseTwo.ManuscriptLatePfAltReduced

/-! # Proposition 12.1, the kernel on the actual alternating locus

The surviving classes evaluate to the squares of the coordinates of
the universal alternating matrix. Doubling columns again proves
independence over the original coefficient field.
-/
namespace PhaseTwo.ManuscriptLate.Pf
noncomputable section
open Finset Minors Minors.Grass
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 930000
variable {α β R S K : Type} [DecidableEq α] [DecidableEq β]
    [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R}
variable {Y : Rect n R} {I H : Col n}
attribute [local instance] alt_domain alt_char
variable (K) [CharP K 2]

def altMapP (n r : ℕ) : Polys K n →ₐ[K] AltRing K n r :=
  evaluation K (pointP (alternating K n r)) 0

theorem altMapP_fixed (n r : ℕ) : (altMapP K n r).range ≤ Fixed K (alternating K n r) :=
  fixed_point _ (Matrix.ext fun i j => (alt_facts K n r).alt.symm j i) true

def repeatColumns (x : Tableau n r true) : Tableau n r true :=
  ⟨columns (duplicate x.val),fun I h => x.property.valid I (in_doubled.mp h),
    fun I h => x.property.allowed I (in_doubled.mp h),ordered_doubled x.property.ordered⟩

theorem repeat_inj : Function.Injective (repeatColumns (n := n) (r := r)) := by
  intro x y he
  apply double_injective
  exact Subtype.ext (Minors.columns_injective (congrArg Subtype.val he))

theorem repeated_value [CharP R 2] (h : Alternating P) (L : Text n) :
    valAt (pointP P) 0 L = valAt P 0 (columns (duplicate L)) := by
  have he (I : Col n) :
      (extended (pointP P) 0).atSet I = (extended P 0).atSet I ^ 2 := by
    rw [alternating_square h,← frobenius_def,extended_map h,
      show (fun i => frobenius R 2 ((0 : Letter n → R) i)) = 0 from funext (fun _ => map_zero _)]
  induction L with
  | nil => rfl
  | cons I L ih =>
    change valAt _ _ _ = valAt P 0 (I :: I :: columns (duplicate L))
    rw [val_cons,val_cons,val_cons,ih,he,pow_two,mul_assoc]

theorem alt_independent (n r : ℕ) :
    LinearIndependent K (productAt (r := r) (alt := true) (pointP (alternating K n r)) 0) := by
  apply LinearIndependent.of_comp (altFrame K n r).toLinearMap
  have he : (altFrame K n r).toLinearMap ∘
      productAt (r := r) (alt := true) (pointP (alternating K n r)) 0 =
      Minors.productAt (witness K n r) ∘ (double ∘ repeatColumns) := by
    funext t
    change altFrame K n r (valAt _ _ t.val) = _
    rw [repeated_value (alt_facts K n r).alt]
    exact altFrame_product K (repeatColumns t)
  rw [he]
  exact (Minors.independent K n r).comp _ (double_injective.comp repeat_inj)

theorem altMapP_kernel (n r : ℕ) :
    RingHom.ker (altMapP K n r).toRingHom = rankIdeal K n r true := by
  have h := alt_facts K n r
  exact kernel_eq K (point_cuts (Matrix.ext fun i j => h.alt.symm j i)
    h.mat (alternating_cut K n r) true) (alt_independent K n r)

end
end PhaseTwo.ManuscriptLate.Pf
