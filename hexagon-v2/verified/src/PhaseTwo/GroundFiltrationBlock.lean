import PhaseTwo.GroundFiltrationInduced
import PhaseTwo.GroundFiltrationPure

/-! # Finite sums of induced modules with their prescribed highest labels -/

namespace PhaseTwo.GroundFiltration
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
variable {K A M L N : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {G : AffineGroup K A} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] [AddCommGroup N] [Module L N]
    {V : G.frobeniusTwist.Representation M} {Z : (G.extendField L).Representation N}
    {F : (G.extendField L).Flag} {d : F.Data}
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}


open GroundSection Module

abbrev Index {α : Type} (I : Finset α) (c : α → ℕ) := Σ a : I, Fin (c a.val)

abbrev Block (d : F.Data) (I : Finset F.P) (c : F.P → ℕ) :=
  (j : Index I c) → GroundSection.induced d j.1.val

def component (d : F.Data) {I : Finset F.P} {c : F.P → ℕ} (j : Index I c) :
    Block d I c →ₗ[K] Relative.Twist K A :=
  (GroundSection.induced d j.1.val).subtype.comp (LinearMap.proj j)

/-- A finite direct sum of honest ground-field spaces of sections, represented
as a finite dependent product. Equivariance is required on every coordinate of
the inclusion into copies of the left regular representation, over all test algebras. -/
structure Split (d : F.Data) (V : G.frobeniusTwist.Representation M) (m : ℤ) (c : F.P → ℕ) where
  support : Finset F.P
  positive : ∀ μ, μ ∈ support ↔ 0 < c μ
  dominant : ∀ μ ∈ support, d.Dominant μ
  height : ∀ μ ∈ support, d.height μ = m
  finite : ∀ μ ∈ support, Module.Finite K (GroundSection.induced d μ)
  e : M ≃ₗ[K] Block d support c
  equivariant : ∀ j, V.TestMap G.frobeniusTwist.leftRegular.rep ((component d j).comp e.toLinearMap)

omit [CharP L 2] in
theorem block_size (d : F.Data) (I : Finset F.P) (c : F.P → ℕ)
    (hf : ∀ μ ∈ I, Module.Finite K (GroundSection.induced d μ)) :
    Module.Finite K (Block d I c) ∧ finrank K (Block d I c) =
      ∑ μ ∈ I, c μ * finrank K (GroundSection.induced d μ) := by
  let _ (j : Index I c) : Module.Finite K (GroundSection.induced d j.1.val) := hf _ j.1.property
  refine ⟨by infer_instance,?_⟩
  rw [Module.finrank_pi_fintype,Fintype.sum_sigma]
  refine Eq.trans ?_ (Finset.sum_attach I (fun μ => c μ * finrank K (GroundSection.induced d μ)))
  refine Finset.sum_congr rfl fun μ _ => ?_
  change (∑ _ : Fin (c μ.val), finrank K (GroundSection.induced d μ.val)) =
    c μ.val * finrank K (GroundSection.induced d μ.val)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]

end
end PhaseTwo.GroundFiltration
