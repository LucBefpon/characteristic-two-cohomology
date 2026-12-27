import PhaseTwo.GroundSequenceStep

/-! # Refining the kernel first and then the image across one interval -/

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


theorem left_series (ht : V.CoeffStable T) (h : Series d V P Q)
    (he : LinearMap.ker f ⊓ T ≤ P) (hk : Q ≤ LinearMap.ker f) :
    Steps d V W f (T ⊔ P) (T ⊔ Q) := by
  refine ABDegree.series_induction
    (C := fun X => X ≤ LinearMap.ker f → Steps d V W f (T ⊔ P) (T ⊔ X)) h
    (fun _ => CharTwo.Chain.refl _) ?_ hk
  intro X Y ch ih hs hy
  have hx := le_trans hs.1 hy
  have ha := le_trans he (link_le ch)
  apply (ih hx).snoc
  refine ⟨sup_le_sup_left hs.1 _,stable_sup ht hs.2.1,?_⟩
  rcases hs.2.2 with hxy|⟨μ,⟨s⟩⟩
  · rw [hxy]
    exact Or.inl rfl
  refine Or.inr ⟨μ,factor_sum s ht (fun _ h => ha ⟨hy h.2,h.1⟩),Or.inl ⟨?_,?_⟩⟩
  · rw [sum_image T hx,sum_image T hy]
  rw [sum_ker hx ha,sum_ker hy (le_trans ha hs.1)]
  exact ⟨s⟩

theorem right_series (ht : V.CoeffStable T) (hf : V.Intertwines W f)
    (h : Series d W P' Q') (he : Q' ≤ T.map f) :
    Steps d V W f (above f T P') (above f T Q') := by
  refine ABDegree.series_induction
    (C := fun X => X ≤ T.map f → Steps d V W f (above f T P') (above f T X)) h
    (fun _ => CharTwo.Chain.refl _) ?_ he
  intro X Y _ ih hs hy
  have hx := le_trans hs.1 hy
  apply (ih hx).snoc
  refine ⟨inf_le_inf_left _ (Submodule.comap_mono hs.1),above_stable hf ht hs.2.1,?_⟩
  rcases hs.2.2 with hxy|⟨μ,⟨s⟩⟩
  · rw [hxy]
    exact Or.inl rfl
  refine Or.inr ⟨μ,⟨factor_above hf ht hy s⟩,Or.inr ⟨?_,?_⟩⟩
  · rw [above_ker,above_ker]
  rw [above_image hx,above_image hy]
  exact ⟨s⟩

theorem splice (hf : V.Intertwines W f) (h : P ≤ Q)
    (hp : V.CoeffStable P) (hq : V.CoeffStable Q)
    (a : Series d V (LinearMap.ker f ⊓ P) (LinearMap.ker f ⊓ Q))
    (b : Series d W (P.map f) (Q.map f)) : Steps d V W f P Q := by
  have ha := left_series (W := W) hp a (le_refl _) inf_le_left
  have hb := right_series hq hf b le_rfl
  rw [sup_eq_left.mpr (inf_le_right : LinearMap.ker f ⊓ P ≤ P)] at ha
  rw [above_eq f h,above_eq f le_rfl,sup_eq_left.mpr (inf_le_right : LinearMap.ker f ⊓ Q ≤ Q)] at hb
  exact ha.trans hb
end
end PhaseTwo.GroundSequence
