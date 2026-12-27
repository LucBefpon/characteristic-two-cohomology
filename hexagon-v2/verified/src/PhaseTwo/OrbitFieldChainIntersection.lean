import PhaseTwo.OrbitFieldChainSquares

/-! # Infinitesimal invariants of an arbitrary orbit closure inside the group coordinate ring -/

namespace PhaseTwo.OrbitFieldChain
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit
variable (X : G.AlgebraAction B) (p : B →ₐ[K] K)


abbrev pull : Closed X p →ₐ[K] A := (OrbitField.action X p).orbitAt (Orbit.point X p)

abbrev image : Subalgebra K A := (pull X p).range

abbrev invariant : Subalgebra K A :=
  ((pull X p).comp (OrbitField.action X p).lieInvariants.val).range

abbrev fullRight : Subalgebra K A := right G (X.schemeStabilizer p).ideal

abbrev redRight : Subalgebra K A := right G (X.schemeStabilizer p).ideal.radical

theorem pull_injective : Function.Injective (pull X p) := (OrbitField.model X p).inj

theorem pull_res (b : B) : pull X p (res X p b) = X.orbitAt p b :=
  DFunLike.congr_fun (OrbitField.compare X p) b

theorem image_eq : image X p = (X.orbitAt p).range := by
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩
    obtain ⟨b,rfl⟩ := res_surj X p a
    exact ⟨b,(pull_res X p b).symm⟩
  rintro _ ⟨b,rfl⟩
  exact ⟨_,pull_res X p b⟩

theorem invariant_le : invariant X p ≤ image X p := by
  rintro _ ⟨b,rfl⟩
  exact ⟨b.val,rfl⟩

theorem image_le : image X p ≤ fullRight X p := by
  rw [image_eq]
  exact orbit_right X p

theorem full_le : fullRight X p ≤ redRight X p := right_mono Ideal.le_radical

variable [CharP K 2] [Algebra.FiniteType K A]

theorem invariant_square (s : G.Smooth) : invariant X p ≤ squares K A := by
  rintro _ ⟨b,rfl⟩
  exact (OrbitField.action X p).orbitAt_square _ s
    (show b.val ∈ (OrbitField.action X p).firstInvariants by
      rw [first_eq_lie]; exact b.property)

theorem invariant_of_square {b : Closed X p} (hb : pull X p b ∈ squares K A) :
    b ∈ (OrbitField.action X p).lieInvariants := by
  have he : pull X p b ∈ G.leftRegular.lieInvariants := by
    rw [← first_eq_lie]
    exact G.leftRegular.squares_le hb
  intro v
  apply pull_injective
  rw [map_zero,← Equivariant.on_deriv (OrbitField.orbit_equivariant _ _)]
  exact he v

/-- No geometric orbit classification is needed for this equality. -/
theorem intersection (s : G.Smooth) : invariant X p = image X p ⊓ squares K A := by
  apply le_antisymm (le_inf (invariant_le X p) (invariant_square X p s))
  rintro _ ⟨⟨b,rfl⟩,hb⟩
  exact ⟨⟨b,invariant_of_square X p hb⟩,rfl⟩

theorem coordinate_squares : relative (image X p) ≤ invariant X p := by
  apply relative_le
  rintro _ ⟨b,rfl⟩
  have hb : b^2 ∈ (OrbitField.action X p).lieInvariants := by
    rw [← first_eq_lie]
    exact (OrbitField.action X p).squares_le (sq_mem K b)
  exact ⟨⟨b^2,hb⟩,by change pull X p (b^2) = (pull X p b)^2; rw [map_pow]⟩

end
end PhaseTwo.OrbitFieldChain
