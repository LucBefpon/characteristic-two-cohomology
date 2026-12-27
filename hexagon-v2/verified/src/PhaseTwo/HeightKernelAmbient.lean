import PhaseTwo.HeightKernelDegree

/-! # Embedding a filtered degreewise linear kernel back in its ambient algebra -/

namespace PhaseTwo.HeightKernel
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Symbol CharTwo.AffineGroup.Flag.Data
open CharTwo.ExtensionA204.OrbitAndOrdinary
open LeviCheck _root_.PhaseTwo.ABDegree
set_option autoImplicit false
set_option maxHeartbeats 720000
variable {K A M N : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {L : AffineGroup K A} {F : L.Flag} {d : F.Data}
    {V : L.Representation M} {Z : L.Representation N}
    {P Q S T U : Submodule K M} {α μ : F.P} {m : ℤ} {x y : M}
variable [CharP K 2] [Algebra.FiniteType K A]
    {D : Submodule K N} {f : S →ₗ[K] D} {p : M →ₗ[K] N} {red : L.Reductive}


theorem degree_ambient (u : DegreeRestriction red d V Z f)
    (he : ∀ x, (f x).val = p x.val) (m : ℤ) :
    Submodule.map S.subtype (LinearMap.ker f ⊓ d.W u.source m) =
      S ⊓ (LinearMap.ker p ⊓ d.W V m) := by
  rw [u.source_level]
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨x.property,LinearMap.mem_ker.mpr ((he x).symm.trans
      (congrArg Subtype.val (LinearMap.mem_ker.mp hx.1))),hx.2⟩
  intro x hx
  let y : S := ⟨x,hx.1⟩
  have h : f y = 0 := Subtype.ext ((he y).trans (LinearMap.mem_ker.mp hx.2.1))
  exact ⟨y,⟨LinearMap.mem_ker.mpr h,hx.2.2⟩,rfl⟩

theorem ambient_count (u : DegreeRestriction red d V Z f)
    (he : ∀ x, (f x).val = p x.val) (μ : F.P) :
    multiplicity d u.source (LinearMap.ker f) μ =
      multiplicity d V (S ⊓ LinearMap.ker p) μ := by
  have h := (Representation.intertwines_points (L.separating_of_smooth red.smooth) _ _ _).mp
    ((Representation.intertwines_test _ _ _).mpr u.source_map)
  have e : (LinearMap.ker f).map S.subtype = S ⊓ LinearMap.ker p := by
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨x.property,LinearMap.mem_ker.mpr ((he x).symm.trans
        (congrArg Subtype.val (LinearMap.mem_ker.mp hx)))⟩
    intro x hx
    let y : S := ⟨x,hx.1⟩
    have hz : f y = 0 := Subtype.ext ((he y).trans (LinearMap.mem_ker.mp hx.2))
    exact ⟨y,LinearMap.mem_ker.mpr hz,rfl⟩
  rw [← e]
  exact multiplicity_image (V := u.source) (Z := V) (f := S.subtype)
    (fun g x => (h g x).symm) S.subtype_injective d _ μ


end
end PhaseTwo.HeightKernel
