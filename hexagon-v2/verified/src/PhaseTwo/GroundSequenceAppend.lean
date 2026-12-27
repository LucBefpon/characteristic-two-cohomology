import PhaseTwo.GroundSequenceSides

/-! # Adding earlier degrees preserves alignment of the three filtrations -/

namespace PhaseTwo.GroundSequence
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
variable {K A M L N : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {G : AffineGroup K A} [Field L] [Algebra K L]
    [Infinite L] [AddCommGroup N] [Module L N]
    {V : G.frobeniusTwist.Representation M} {Z : (G.extendField L).Representation N}
    {F : (G.extendField L).Flag} {d : F.Data}
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
open GroundFiltration HeightKernel GroundSection
variable {P Q T S : Submodule K M} {μ : F.P} {D : Type} [AddCommGroup D] [Module K D]
    {W : G.frobeniusTwist.Representation D} {f : M →ₗ[K] D} {P' Q' : Submodule K D}


omit [CharP K 2] in
theorem ker_sup (h : T.map f ⊓ Q.map f ≤ ⊥) :
    LinearMap.ker f ⊓ (T ⊔ Q) =
      (LinearMap.ker f ⊓ T) ⊔ (LinearMap.ker f ⊓ Q) := by
  refine le_antisymm ?_ (sup_le (inf_le_inf_left _ le_sup_left)
    (inf_le_inf_left _ le_sup_right))
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx.2
  have e : f y + f z = 0 := (map_add f y z).symm.trans (LinearMap.mem_ker.mp hx.1)
  have u : f y = 0 := (Submodule.mem_bot K).mp
    (h ⟨⟨y,hy,rfl⟩,⟨-z,Q.neg_mem hz,(map_neg f z).trans (eq_neg_of_add_eq_zero_left e).symm⟩⟩)
  rw [u,zero_add] at e
  exact Submodule.mem_sup.mpr
    ⟨y,⟨LinearMap.mem_ker.mpr u,hy⟩,z,⟨LinearMap.mem_ker.mpr e,hz⟩,rfl⟩

theorem Step.append (h : Step d V W f P Q) (hf : V.Intertwines W f)
    (ht : V.CoeffStable T) (hi : T ⊓ Q ≤ ⊥) (hu : T.map f ⊓ Q.map f ≤ ⊥) :
    Step d V W f (T ⊔ P) (T ⊔ Q) := by
  refine ⟨sup_le_sup_left h.1 _,stable_sup ht h.2.1,?_⟩
  rcases h.2.2 with rfl | ⟨μ,⟨s⟩,a⟩
  · exact Or.inl rfl
  refine Or.inr ⟨μ,factor_sum s ht (le_trans hi bot_le),?_⟩
  have hp := le_trans (inf_le_inf_left _ (Submodule.map_mono (f := f) h.1)) hu
  rw [ker_sup hp,ker_sup hu,Submodule.map_sup,Submodule.map_sup]
  have st : Step d V W f T T := ⟨le_rfl,ht,Or.inl rfl⟩
  rcases a with ⟨e,⟨k⟩⟩|⟨e,⟨b⟩⟩
  · refine Or.inl ⟨congrArg (_ ⊔ ·) e,factor_sum k (st.left hf).2.1 ?_⟩
    exact le_trans (inf_le_inf inf_le_right inf_le_right) (le_trans hi bot_le)
  exact Or.inr ⟨congrArg (_ ⊔ ·) e,factor_sum b (st.right hf).2.1 (le_trans hu bot_le)⟩
end
end PhaseTwo.GroundSequence
