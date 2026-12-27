import PhaseTwo.GroundSequenceSum
import PhaseTwo.GroundSequencePreimage

/-! # A refinement step in exactly one term of a short exact sequence -/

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


/-- Each proper step has a source label. The same label occurs on the
kernel while the image is fixed, or on the image with fixed kernel. -/
def Step (d : F.Data) (V : G.frobeniusTwist.Representation M)
    (W : G.frobeniusTwist.Representation D) (f : M →ₗ[K] D)
    (P Q : Submodule K M) : Prop :=
  P ≤ Q ∧ V.CoeffStable Q ∧
  (P = Q ∨ ∃ μ, Nonempty (Factor d V P Q μ) ∧
    ((P.map f = Q.map f ∧
      Nonempty (Factor d V (LinearMap.ker f ⊓ P) (LinearMap.ker f ⊓ Q) μ)) ∨
    (LinearMap.ker f ⊓ P = LinearMap.ker f ⊓ Q ∧
      Nonempty (Factor d W (P.map f) (Q.map f) μ))))

abbrev Steps (d : F.Data) (V : G.frobeniusTwist.Representation M)
    (W : G.frobeniusTwist.Representation D) (f : M →ₗ[K] D) :=
  CharTwo.Chain (Step d V W f)

theorem Steps.trans (h : Steps d V W f P Q) (g : Steps d V W f Q T) :
    Steps d V W f P T := ABDegree.series_induction (C := Steps d V W f P) g h
  fun _ _ _ ch s => CharTwo.Chain.snoc ch s

theorem link_le (h : Series d V P Q) : P ≤ Q :=
  ABDegree.series_induction (C := fun X => P ≤ X) h le_rfl fun _ _ _ a b => le_trans a b.1

omit [CharP K 2] in
theorem sum_image (T : Submodule K M) (h : Q ≤ LinearMap.ker f) :
    (T ⊔ Q).map f = T.map f := by
  have he : Q.map f = ⊥ := by
    apply bot_unique
    rintro _ ⟨x,hx,rfl⟩
    exact (Submodule.mem_bot K).mpr (LinearMap.mem_ker.mp (h hx))
  rw [Submodule.map_sup,he,sup_bot_eq]

omit [CharP K 2] in
theorem sum_ker (h : Q ≤ LinearMap.ker f) (he : LinearMap.ker f ⊓ T ≤ Q) :
    LinearMap.ker f ⊓ (T ⊔ Q) = Q := by
  refine le_antisymm (fun x hx => ?_) (le_inf h le_sup_right)
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx.2
  have ha : y ∈ LinearMap.ker f := by
    simpa only [add_sub_cancel_right] using (LinearMap.ker f).sub_mem hx.1 (h hz)
  exact Q.add_mem (he ⟨ha,hy⟩) hz

omit [CharP K 2] in
theorem above_eq (f : M →ₗ[K] D) (h : P ≤ Q) :
    above f Q (P.map f) = P ⊔ (LinearMap.ker f ⊓ Q) := by
  refine le_antisymm ?_ (sup_le (fun x hx => ⟨h hx,x,hx,rfl⟩) (fun x hx => ⟨hx.2,?_⟩))
  · rintro x ⟨hx,y,hy,he⟩
    refine Submodule.mem_sup.mpr ⟨y,hy,x-y,⟨LinearMap.mem_ker.mpr ?_,Q.sub_mem hx (h hy)⟩,?_⟩
    · rw [map_sub,he,sub_self]
    rw [add_comm,sub_add_cancel]
  change f x ∈ P.map f
  rw [LinearMap.mem_ker.mp hx.1]
  exact Submodule.zero_mem _
end
end PhaseTwo.GroundSequence
