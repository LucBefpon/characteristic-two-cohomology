import PhaseTwo.GroundSequenceJoin
import PhaseTwo.GroundSequenceSeries
import PhaseTwo.GroundSequenceLayers

/-! # One compatible good filtration through all height cuts in a degree -/

namespace PhaseTwo.GroundSequence
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
variable {K A M L N : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {G : AffineGroup K A} [Field L] [Algebra K L]
    [IsAlgClosed L] [AddCommGroup N] [Module L N]
    {V : G.frobeniusTwist.Representation M} {Z : (G.extendField L).Representation N}
    {F : (G.extendField L).Flag} {d : F.Data}
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
open GroundFiltration HeightKernel GroundSection
variable {P Q T S : Submodule K M} {μ : F.P} {D : Type} [AddCommGroup D] [Module K D]
    {W : G.frobeniusTwist.Representation D} {f : M →ₗ[K] D} {P' Q' : Submodule K D}


variable {R : ℤ → Submodule K M} {U : ℤ → Submodule K D} {c c₀ c₁ : F.P → ℕ}

theorem layer_series (h : Refined d V T R c) (m : ℤ) (hle : R (m-1) ≤ R m) :
    Series d V (R (m-1)) (R m) := by
  obtain ⟨a,⟨s⟩⟩ := h.split m
  exact s.series hle

/-- A common chain of proper factors, passing through all degree and height cuts. -/
def Joint (d : F.Data) (V : G.frobeniusTwist.Representation M)
    (W : G.frobeniusTwist.Representation D) (f : M →ₗ[K] D) (T : Submodule K M)
    (R : ℤ → Submodule K M) : Prop :=
  Module.Finite K T ∧ ∃ J : Common d V W f T, ∀ m, ∃ i, J.stage i = R m

theorem joint (hf : V.Intertwines W f) (h : Refined d V T R c)
    (k : Refined d V P (fun m => LinearMap.ker f ⊓ R m) c₀)
    (b : Refined d W Q' U c₁)
    (hu : ∀ m, (R m).map f = U m) (h₀ : R (-1) = ⊥) (hm : Monotone R)
    (he : ∀ x ∈ T, ∃ m, x ∈ R m) : Joint d V W f T R := by
  let B (n : ℕ) := R ((n:ℤ)-1)
  have hle (m : ℤ) : R m ≤ T := by
    obtain ⟨J,_,hJ⟩ := h.filtration
    obtain ⟨i,hi⟩ := hJ m
    exact hi ▸ J.le i
  have heq (m : ℤ) : ∃ n, B n = R m := by
    rcases le_or_gt (-1) m with h|h
    · exact ⟨(m+1).toNat,congrArg R (by omega)⟩
    have h' : R m = ⊥ := bot_unique (le_trans (hm h.le) h₀.le)
    exact ⟨0,by simp [B,h',h₀]⟩
  let := h.finite
  have hb (n : ℕ) : Module.Finite K (B n) :=
    Module.Finite.of_injective (Submodule.inclusion (hle _)) (Submodule.inclusion_injective _)
  have hex (x : M) (hx : x ∈ T) : ∃ n, x ∈ B n := by
    obtain ⟨m,hy⟩ := he x hx
    obtain ⟨n,hn⟩ := heq m
    exact ⟨n,hn.ge hy⟩
  have steps (n : ℕ) : Steps d V W f (B n) (B (n+1)) := by
    have hl : R ((n:ℤ)-1) ≤ R n := hm (by omega)
    simp only [B,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    refine splice hf hl (cut_stable h _) (cut_stable h _)
      (layer_series k _ (inf_le_inf_left _ hl)) ?_
    rw [hu,hu]
    exact layer_series b _ (by rw [← hu,← hu]; exact Submodule.map_mono hl)
  obtain ⟨J,hJ⟩ := GroundSequence.join (R := B) hf (by simp [B,h₀])
    (fun n => cut_stable h _) hb (fun n => hle _) hex steps
  refine ⟨h.finite,J,fun m => ?_⟩
  obtain ⟨n,hn⟩ := heq m
  obtain ⟨i,hi⟩ := hJ n
  exact ⟨i,hi.trans hn⟩
end
end PhaseTwo.GroundSequence
