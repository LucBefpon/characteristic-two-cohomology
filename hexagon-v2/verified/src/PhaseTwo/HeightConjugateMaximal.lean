import PhaseTwo.HeightConjugateSlice

/-! # Maximality of the extended torus via its zero adjoint weight -/

noncomputable section
namespace PhaseTwo.HeightConjugate
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {r : ℕ} {T : G.Torus r} {F : G.Flag} {d : F.Data}
    {L : Type} [Field L] [Algebra K L]


variable (L)
variable [CharP K 2] [IsAlgClosed K] [CharP L 2] [IsAlgClosed L] [Algebra.FiniteType K A]

omit [CharP K 2] [CharP L 2] [Algebra.FiniteType K A] [IsAlgClosed L] in
theorem detect (h : T.SelfCentralizing) (sep : (G.extendField L).separating)
    {v : (G.extendField L).lie} (hv : (scalar_torus L T).Weight 0 v)
    (he : ∀ i, v.val.lin (1 ⊗ₜ[K] T.charLift (dualChar (Pi.basisFun ℤ (Fin r)) i)) = 0) :
    v = 0 := by
  apply slice_zero
  intro p
  have hm := h _ (slice_weight sep hv p)
  have eq := (T.cocharacter_frame (Pi.basisFun ℤ (Fin r))).sum hm
  rw [← eq]
  apply Finset.sum_eq_zero
  intro i _
  rw [T.dChar_apply,slice_eval,he,map_zero,zero_smul]

theorem scalar_maximal (red : G.Reductive) (hT : T.Maximal) :
    (scalar_torus L T).Maximal := by
  intro n U hU
  have sep := (G.extendField L).separating_of_smooth (red.extendField L).smooth
  let Y := G.extendField L
  let b (i : Fin r) := T.charLift (dualChar (Pi.basisFun ℤ (Fin r)) i)
  let f : (subgroupLie U.τ.range) →ₗ[L] (Fin r → L) := LinearMap.pi fun i =>
    (Y.jetCovector ((1 : L) ⊗ₜ[K] b i)).comp (subgroupLie U.τ.range).subtype
  have hi : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro v hv
    apply (Submodule.mem_bot L).mpr
    apply Subtype.ext
    have hw : (scalar_torus L T).Weight 0 v.val := by
      intro t
      obtain ⟨u,hu⟩ := hU (show (scalar_torus L T).τ t ∈ (scalar_torus L T).τ.range from ⟨t,rfl⟩)
      rw [← hu,U.tangent_weight_zero v.property,character_zero,character_zero]
    exact detect L (T.self_of_maximal red hT) sep hw
      (fun i => congrFun (LinearMap.mem_ker.mp hv) i)
  apply Torus.range_eq_of_rank hU
  have hm := LinearMap.finrank_le_finrank_of_injective hi
  rwa [U.lie_rank,Module.finrank_pi,Fintype.card_fin] at hm

theorem scalar_pair (red : G.Reductive) (d : F.Data) :
    ∃ B C : Subgroup ((G.extendField L).Point L),
      (G.extendField L).Borel B ∧ (G.extendField L).Borel C ∧
      B ⊓ C = (scalar_torus L F.T).τ.range ∧
      (scalar_torus L F.T).half d.twiceRho ≤ B := by
  let := (red.extendField L).domain
  let T := scalar_torus L F.T
  obtain ⟨B,hB,h⟩ := (T.half_solvable d.twiceRho).in_borel
  obtain ⟨C,⟨hC,hBC⟩,_⟩ := T.existsUnique_opposite (red.extendField L)
    (scalar_maximal L red F.maximal) hB ((T.torus_half _).trans h)
  exact ⟨B,C,hB,hC,hBC,h⟩

end PhaseTwo.HeightConjugate
end
