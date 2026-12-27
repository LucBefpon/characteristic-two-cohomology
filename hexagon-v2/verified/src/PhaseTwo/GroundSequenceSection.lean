import PhaseTwo.HeightKernelExact

/-! # Rationally split short exact sequences and their sections -/

namespace PhaseTwo.GroundSequence
noncomputable section
open CharTwo CharTwo.AffineGroup HeightKernel
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 560000
variable {K A M N D : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [AddCommGroup D] [Module K D]
    {G : AffineGroup K A}
    {V : G.Representation M} {W : G.Representation N} {Z : G.Representation D}
    {j : M →ₗ[K] N} {f : N →ₗ[K] D}


/-- The two complementary projections are equivariant on arbitrary test algebras. -/
structure SplitExact (V : G.Representation M) (W : G.Representation N) (Z : G.Representation D)
    (j : M →ₗ[K] N) (f : N →ₗ[K] D) extends UniversalExact V W Z j f where
  retract : N →ₗ[K] M
  lift : D →ₗ[K] N
  retract_test : W.TestMap V retract
  lift_test : Z.TestMap W lift
  left : retract.comp j = LinearMap.id
  right : f.comp lift = LinearMap.id
  zero : retract.comp lift = 0
  total : j.comp retract + lift.comp f = LinearMap.id

theorem split_of_retract (h : UniversalExact V W Z j f)
    (a : N →ₗ[K] M) (ha : W.TestMap V a) (hl : a.comp j = LinearMap.id) :
    Nonempty (SplitExact V W Z j f) := by
  let t := (LinearMap.id : N →ₗ[K] N) - j.comp a
  have hl' (x) : a (j x) = x := LinearMap.congr_fun hl x
  have hj (x) : f (j x) = 0 := (h.exact _).mpr ⟨x,rfl⟩
  have hk : LinearMap.ker f ≤ LinearMap.ker t := by
    intro x hx
    obtain ⟨y,rfl⟩ := (h.exact _).mp (LinearMap.mem_ker.mp hx)
    exact LinearMap.mem_ker.mpr (show j y - j (a (j y)) = 0 by rw [hl',sub_self])
  let s := LinearMap.liftOfSurjective h.surjective ⟨t,hk⟩
  have hs (x) : s (f x) = x - j (a x) := LinearMap.equivOfSurjective_apply h.surjective hk
  refine ⟨⟨h,a,s,ha,?_,hl,?_,?_,?_⟩⟩
  · apply (Representation.intertwines_test _ _ _).mp
    apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
    intro u y
    obtain ⟨x,rfl⟩ := h.surjective y
    have hf := (Bar.FiniteGroup.intertwines_all _ _ _).mp
      ((Representation.intertwines_test _ _ _).mpr h.projection)
    have hi := (Bar.FiniteGroup.intertwines_all _ _ _).mp
      ((Representation.intertwines_test _ _ _).mpr h.inclusion)
    have hb := (Bar.FiniteGroup.intertwines_all _ _ _).mp
      ((Representation.intertwines_test _ _ _).mpr ha)
    rw [hf,hs,hs,map_sub,hi,hb]
  · ext y
    obtain ⟨x,rfl⟩ := h.surjective y
    rw [LinearMap.comp_apply,hs,map_sub,hj,sub_zero,LinearMap.id_apply]
  · ext y
    obtain ⟨x,rfl⟩ := h.surjective y
    rw [LinearMap.comp_apply,hs,map_sub,hl',sub_self,LinearMap.zero_apply]
  ext x
  rw [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,hs,add_comm,sub_add_cancel,
    LinearMap.id_apply]
end
end PhaseTwo.GroundSequence
