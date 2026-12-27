import PhaseTwo.HeightGradedRees

/-! # Base change of the shift ideal and the associated graded algebra -/

namespace PhaseTwo.HeightGraded
noncomputable section
open CharTwo HeightField
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra L S]
    {U : Increasing K R} {V : Increasing L S} {e : R →+* S}

/-- Taking coefficients commutes with a compatible pair of linear maps. -/
theorem part_linear {A B : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra L B]
    {i : A →+* B} (h : Scalar.Extends K L i) (k : Scalar.Extends K L e)
    (p : A →ₗ[K] R) (q : B →ₗ[L] S) (hp : ∀ a, q (i a) = e (p a))
    (u : L →ₗ[K] K) (x : B) : p (h.part u x) = k.part u (q x) := by
  obtain ⟨s,hs⟩ := h.expand x
  rw [← hs,map_sum,map_sum,map_sum,map_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [h.part_smul,map_smul,map_smul,hp,k.part_smul]

namespace Base
variable (b : Base U V e)

theorem rees_part (u : L →ₗ[K] K) (y : V.rees) (m : ℤ) :
    (b.rees_extends.part u y).val.coeff m = b.scalar.part u (y.val.coeff m) :=
  part_linear b.rees_extends b.scalar
    ((U.space m).subtype.comp (U.toIndexedAlgebra.component m))
    ((V.space m).subtype.comp (V.toIndexedAlgebra.component m))
    (fun a => b.coeff a m) u y

theorem shift_map : U.shift.map b.reesMap = V.shift := by
  apply b.rees_extends.ideal_eq
  · intro x hx m
    rw [b.coeff]
    exact b.mem _ (hx m)
  intro y hy u m
  rw [b.rees_part]
  exact b.part_mem _ u (hy m)

theorem shift_iff (x : U.rees) : b.reesMap x ∈ V.shift ↔ x ∈ U.shift := by
  rw [← b.shift_map,b.rees_extends.map_mem_iff]

/-- Quotient of the coefficient map by the shift in filtration degree. -/
def theta : U.Gr →+* V.Gr := Scalar.quotient b.reesMap b.shift_map

theorem theta_proj (x : U.rees) : b.theta (U.proj x) = V.proj (b.reesMap x) := rfl

theorem extends_theta : Scalar.Extends K L (A := U.Gr) (B := V.Gr) b.theta := by
  apply b.rees_extends.quotient U.proj V.proj U.proj_surjective V.proj_surjective
    (fun x => (b.theta_proj x).symm)
  intro u x hx
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply b.rees_extends.part_mem
  rw [b.shift_map]
  exact Ideal.Quotient.eq_zero_iff_mem.mp hx

theorem theta_term (m : ℤ) (x : U.space m) :
    b.theta (U.term m x) = V.term m ⟨e x.val,b.mem m x.property⟩ :=
  congrArg V.proj (b.reesMap_incl m x)

theorem theta_component (m : ℤ) (z : U.Gr) :
    b.theta (U.component m z) = V.component m (b.theta z) := by
  obtain ⟨a,rfl⟩ := U.proj_surjective z
  change b.theta (U.term m (U.toIndexedAlgebra.component m a)) =
    V.term m (V.toIndexedAlgebra.component m (b.reesMap a))
  rw [b.theta_term]
  exact congrArg (V.term m) (Subtype.ext (b.coeff a m).symm)

theorem part_component (u : L →ₗ[K] K) (m : ℤ) (z : V.Gr) :
    U.component m (b.extends_theta.part u z) = b.extends_theta.part u (V.component m z) :=
  part_linear b.extends_theta b.extends_theta (U.component m) (V.component m)
    (fun a => (b.theta_component m a).symm) u z

theorem part_term (u : L →ₗ[K] K) (m : ℤ) (y : V.space m) :
    b.extends_theta.part u (V.term m y) =
      U.term m ⟨b.scalar.part u y.val,b.part_mem m u y.property⟩ := by
  let x := V.toIndexedAlgebra.incl m y
  have he : U.toIndexedAlgebra.component m (b.rees_extends.part u x) =
      ⟨b.scalar.part u y.val,b.part_mem m u y.property⟩ := by
    apply Subtype.ext
    rw [← IndexedAlgebra.component_incl V.toIndexedAlgebra m y]
    exact b.rees_part u x m
  have h := b.rees_extends.part_natural b.extends_theta U.proj V.proj
    (fun x => (b.theta_proj x).symm) u x
  rw [← he]
  change b.extends_theta.part u (V.term m y) =
    U.component m (U.proj (b.rees_extends.part u x))
  rw [← h,b.part_component]
  change _ = b.extends_theta.part u (V.component m (V.term m y))
  rw [V.component_term]

end Base
end
end PhaseTwo.HeightGraded
