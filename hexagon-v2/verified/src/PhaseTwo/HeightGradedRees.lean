import PhaseTwo.HeightSubspace
import CharTwo.Increasing
import CharTwo.ScalarQuotient

/-! # Change of fields for increasing filtrations and their Rees rings -/

namespace PhaseTwo.HeightGraded
noncomputable section
open CharTwo HeightField
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra L S]
    {U : Increasing K R} {V : Increasing L S} {e : R →+* S}

/-- The ground map is a scalar extension of algebras and identifies
each layer after extension of scalars. -/
structure Base (U : Increasing K R) (V : Increasing L S) (e : R →+* S) : Prop where
  scalar : Scalar.Extends K L e
  layers : ∀ m, extendSpace scalar (U.space m) = V.space m

namespace Base
variable (b : Base U V e)

include b in
theorem mem_iff (m : ℤ) (x : R) : e x ∈ V.space m ↔ x ∈ U.space m := by
  rw [← b.layers m, mem_ground_extend]

include b in
theorem mem (m : ℤ) {x : R} (hx : x ∈ U.space m) : e x ∈ V.space m :=
  (b.mem_iff m x).mpr hx

theorem part_mem (m : ℤ) (p : L →ₗ[K] K) {x : S} (hx : x ∈ V.space m) :
    b.scalar.part p x ∈ U.space m := by
  rw [← b.layers m] at hx
  exact (mem_extendSpace _ _ _).mp hx p

/-- Every linear image of an extended layer is spanned by images
of the corresponding ground layer. -/
theorem image_mem {D : Type} [AddCommGroup D] [Module L D]
    (m : ℤ) (q : V.space m →ₗ[L] D) (P : Submodule L D)
    (hq : ∀ x : U.space m, q ⟨e x.val,b.mem m x.property⟩ ∈ P)
    (y : V.space m) : q y ∈ P := by
  obtain ⟨s,hs⟩ := b.scalar.expand y.val
  let x (j : Scalar.Idx K L) : U.space m :=
    ⟨_,b.part_mem m ((Scalar.basis K L).coord j) y.property⟩
  have he : ∑ j ∈ s, Scalar.basis K L j •
      (⟨e (x j).val,b.mem m (x j).property⟩ : V.space m) = y := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact hs
  rw [← he,map_sum]
  exact P.sum_mem fun j _ => by rw [map_smul]; exact P.smul_mem _ (hq _)

/-- The canonical coefficient homomorphism of the Rees rings. -/
def reesMap : U.rees →+* V.rees where
  toFun a := ⟨AddMonoidAlgebra.mapRingHom ℤ e a.val,fun m => by
    rw [AddMonoidAlgebra.coeff_mapRingHom]
    exact b.mem m (a.property m)⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

theorem coeff (a : U.rees) (m : ℤ) : (b.reesMap a).val.coeff m = e (a.val.coeff m) :=
  AddMonoidAlgebra.coeff_mapRingHom e a.val m

theorem reesMap_incl (m : ℤ) (x : U.space m) :
    b.reesMap (U.toIndexedAlgebra.incl m x) =
      V.toIndexedAlgebra.incl m ⟨e x.val,b.mem m x.property⟩ :=
  Subtype.ext (AddMonoidAlgebra.mapRingHom_single e m x.val)

theorem rees_extends : Scalar.Extends K L b.reesMap := by
  apply Scalar.Extends.recognize
  · intro c
    apply Subtype.ext
    change AddMonoidAlgebra.mapRingHom ℤ e (AddMonoidAlgebra.single 0 (algebraMap K R c)) =
      AddMonoidAlgebra.single 0 (algebraMap L S (algebraMap K L c))
    rw [AddMonoidAlgebra.mapRingHom_single,b.scalar.scalar]
  · intro y
    induction y using V.toIndexedAlgebra.induction with
    | zero => exact Submodule.zero_mem _
    | add x y hx hy => exact Submodule.add_mem _ hx hy
    | hom m x =>
      apply b.image_mem m
      intro z
      exact Submodule.subset_span ⟨_,b.reesMap_incl m z⟩
  intro s v hz k hk
  apply Subtype.ext
  apply AddMonoidAlgebra.ext
  refine Finsupp.ext fun m => ?_
  let q := (V.space m).subtype.comp (V.toIndexedAlgebra.component m)
  have hh := congrArg q hz
  have he (a : U.rees) : q (b.reesMap a) = e (a.val.coeff m) := b.coeff a m
  simp only [map_sum,map_smul,he,map_zero] at hh
  exact b.scalar.independent s (fun j => (v j).val.coeff m) hh hk

end Base
end
end PhaseTwo.HeightGraded
