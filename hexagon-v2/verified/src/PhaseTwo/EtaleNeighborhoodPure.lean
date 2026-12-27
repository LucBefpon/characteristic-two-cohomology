import PhaseTwo.EtaleNeighborhoodFlat

/-! # Purity by lifting closed points under a flat morphism -/

namespace PhaseTwo.EtaleNeighborhood
noncomputable section
open CharTwo CharTwo.OrbitOpen
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000


variable {K R S : Type} [Field K] [CommRing R] [CommRing S] [Algebra K R]
    [Algebra K S] [Algebra R S] [IsScalarTower K R S]


omit [Algebra K R] [IsScalarTower K R S] in
theorem kills_tensor {I : Ideal R} {v : S →ₐ[K] K}
    (h : ∀ a ∈ I, v (algebraMap R S a) = 0) (z : S ⊗[R] I) :
    v (contract S I z) = 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul s x => rw [contract_tmul,map_mul,h _ x.property,mul_zero]
  | add _ _ ha hb => rw [map_add,map_add,ha,hb,add_zero]

theorem pure_of_points [IsAlgClosed K] [Algebra.FiniteType K R] (h : Flat R S)
    (hl : ∀ u : R →ₐ[K] K, ∃ v : S →ₐ[K] K, v.comp (IsScalarTower.toAlgHom K R S) = u) :
    Pure R S := by
  intro M _ _
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra hn
  let g := LinearMap.toSpanSingleton R M x
  let p := g.rangeRestrict
  have hp : Function.Surjective p := by
    rintro ⟨_,r,rfl⟩
    exact ⟨r,rfl⟩
  let I : Ideal R := LinearMap.ker p
  have hi : I ≠ ⊤ := by
    intro he
    have hu : p 1 = 0 := I.eq_top_iff_one.mp he
    have hu' : (1 : R) • x = 0 := congrArg Subtype.val hu
    exact hn ((one_smul R x).symm.trans hu')
  obtain ⟨Q,hQ,hIQ⟩ := Ideal.exists_le_maximal I hi
  obtain ⟨u,hu⟩ := Vertex.maximal_character K Q
  obtain ⟨v,hv⟩ := hl u
  have hzero : p.lTensor S ((1 : S) ⊗ₜ[R] (1 : R)) = 0 := by
    apply h g.range.subtype g.range.subtype_injective
    rw [map_zero,LinearMap.lTensor_tmul,LinearMap.lTensor_tmul]
    change 1 ⊗ₜ[R] ((1 : R) • x) = 0
    rw [one_smul]
    exact hx
  obtain ⟨z,hz⟩ := from_kernel p hp _ hzero
  have hz' : contract S I z = 1 := by
    change contract S (LinearMap.ker p) z = 1
    rw [contract,LinearMap.comp_apply,hz,LinearEquiv.coe_coe,TensorProduct.rid_tmul,one_smul]
  have hz₀ : v (contract S I z) = 0 := kills_tensor (I := I) (v := v) (fun a ha => by
    change (v.comp (IsScalarTower.toAlgHom K R S)) a = 0
    rw [hv,← RingHom.mem_ker,hu]
    exact hIQ ha) z
  rw [hz',map_one] at hz₀
  exact one_ne_zero hz₀


end
end PhaseTwo.EtaleNeighborhood
