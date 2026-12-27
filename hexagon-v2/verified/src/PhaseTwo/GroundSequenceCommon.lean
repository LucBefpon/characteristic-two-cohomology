import PhaseTwo.GroundSequenceSides

/-! # Strict filtrations on all three terms from a common source chain -/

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


/-- One common sequence before repetitions are removed from the two outer terms. -/
structure Common (d : F.Data) (V : G.frobeniusTwist.Representation M)
    (W : G.frobeniusTwist.Representation D) (f : M →ₗ[K] D) (T : Submodule K M)
    extends Filtration d V T where
  natural : V.Intertwines W f
  aligned : ∀ n, Step d V W f (stage n) (stage (n+1))

def Prunes (d : F.Data) (V : G.frobeniusTwist.Representation M)
    (T : Submodule K M) (b : ℕ → Submodule K M) : Prop :=
  ∃ (J : Filtration d V T) (j : ℕ → ℕ), j 0 = 0 ∧ StrictMono j ∧
    J.stage = b ∘ j ∧ ∀ n, ∃ i, J.stage i = b n

theorem prune {b : ℕ → Submodule K M}
    (h₀ : b 0 = ⊥) (hle : ∀ n, b n ≤ T) (he : ∀ x ∈ T, ∃ n, x ∈ b n)
    (hfin : ∀ n, Module.Finite K (b n)) (hs : ∀ n, Link d V (b n) (b (n+1))) :
    Prunes d V T b := by
  have hm := monotone_nat_of_le_succ (fun n => (hs n).1)
  obtain ⟨j,hj,hmono,hstrict,hstep,hr⟩ := LeviCheck.reindex b hm hle he hfin hs
  refine ⟨⟨b ∘ j,by simp only [Function.comp_apply,hj,h₀],hm.comp hmono.monotone,
    fun _ => hle _,?_,hstrict,?_,fun n => (hstep n).2.2⟩,j,hj,hmono,rfl,hr⟩
  · intro x hx
    obtain ⟨n,hn⟩ := he x hx
    obtain ⟨i,hi⟩ := hr n
    exact ⟨i,hi.ge hn⟩
  intro n
  cases n with
  | zero => rw [Function.comp_apply,hj,h₀]; exact stable_bot V
  | succ n => exact (hstep n).2.1

namespace Common
variable (J : Common d V W f T)

theorem kernel :
    Prunes d V (LinearMap.ker f ⊓ T) (fun n => LinearMap.ker f ⊓ J.stage n) := by
  refine prune (by rw [J.zero,inf_bot_eq]) (fun n => inf_le_inf_left _ (J.le n))
    ?_ ?_ (fun n => (J.aligned n).left J.natural)
  · intro x hx
    obtain ⟨n,hn⟩ := J.exhaustive _ hx.2
    exact ⟨n,hx.1,hn⟩
  intro n
  let := (J.strict n).1
  exact Module.Finite.of_injective (Submodule.inclusion inf_le_right)
    (Submodule.inclusion_injective _)

theorem image : Prunes d W (T.map f) (fun n => (J.stage n).map f) := by
  refine prune (by rw [J.zero,Submodule.map_bot]) (fun n => Submodule.map_mono (J.le n))
    ?_ ?_ (fun n => (J.aligned n).right J.natural)
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨n,hn⟩ := J.exhaustive _ hx
    exact ⟨n,x,hn,rfl⟩
  intro n
  let := (J.strict n).1
  exact Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp (J.strict n).1).map _)

theorem rational (n : ℕ) :
    Nonempty (ExactLayers V W (show (J.stage n).map f = _ from rfl)
      (show (J.stage (n+1)).map f = _ from rfl)) :=
  (J.aligned n).exact J.natural (J.stable n)

end Common
end
end PhaseTwo.GroundSequence
