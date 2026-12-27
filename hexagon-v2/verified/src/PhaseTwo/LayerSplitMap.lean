import PhaseTwo.LayerSplitLinear

/-! # Transporting a rational map to split coordinates -/

namespace PhaseTwo.LayerSplit
noncomputable section
open CharTwo CharTwo.AffineGroup HeightKernel HeightField GroundSequence Isotypic
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 620000
variable {K E A B M N M' N' : Type} [Field K] [Field E] [Algebra K E]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra E B]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    [AddCommGroup M'] [Module E M'] [AddCommGroup N'] [Module E N']
    {G : AffineGroup K A} {H : AffineGroup E B}
    {V : G.Representation M} {W : G.Representation N}
    {V' : H.Representation M'} {W' : H.Representation N'}
    {j : H.Isomorphism (G.extendField E)}
    (p : Change j V V') (q : Change j W W')

def transport (T : M →ₗ[K] N) : M' →ₗ[E] N' :=
  q.e.toLinearMap.comp ((T.baseChange E).comp p.e.symm.toLinearMap)

theorem transport_apply (T : M →ₗ[K] N) (x : E ⊗[K] M) :
    transport p q T (p.e x) = q.e (T.baseChange E x) := by
  change q.e (T.baseChange E (p.e.symm (p.e x))) = _
  rw [p.e.symm_apply_apply]

theorem transport_test {T : M →ₗ[K] N} (ht : V.TestMap W T) :
    V'.TestMap W' (transport p q T) := by
  have h (u : G.Dual) : (W.action u).comp T = T.comp (V.action u) :=
    LinearMap.ext ((Bar.FiniteGroup.intertwines_all _ _ _).mp
      ((Representation.intertwines_test _ _ _).mpr ht) u)
  apply (Representation.intertwines_test _ _ _).mp
  intro x
  obtain ⟨x,rfl⟩ := p.e.surjective x
  apply lifted_separate j
  intro u
  rw [Bar.FiniteGroup.slice_map]
  change W'.action _ (transport p q T (p.e x)) = transport p q T (V'.action _ (p.e x))
  rw [transport_apply,p.action,q.action,transport_apply,← LinearMap.comp_apply,
    ← LinearMap.baseChange_comp,h,LinearMap.baseChange_comp,LinearMap.comp_apply]

theorem extract_transport (T : M →ₗ[K] N) : extract q p (transport p q T) = T := by
  apply LinearMap.ext
  intro x
  rw [extract_apply,transport_apply,q.e.symm_apply_apply,LinearMap.baseChange_tmul,
    slice_tmul,GaloisProjection.coefficient_one,one_smul]
end
end PhaseTwo.LayerSplit
