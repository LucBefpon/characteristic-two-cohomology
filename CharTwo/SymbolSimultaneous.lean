import CharTwo.SymbolWeights
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.FieldTheory.IsAlgClosed.Spectrum

/-!
# Simultaneous eigenvectors and irreducible subrepresentations
-/
namespace CharTwo.Symbol
open Module.End
noncomputable section
set_option autoImplicit false

variable {K V H ι : Type} [Field K] [AddCommGroup V] [Module K V] [Group H]
    {π : Action K H V} {W : Submodule K V}

namespace Weights.Stable

def restrict (h : Weights.Stable π W) : Action K H W where
  toFun b := (π b).restrict (h b)
  map_one' := by
    ext x
    change π 1 x.val = x.val
    rw [map_one,one_apply_eq_self]
  map_mul' b c := by
    ext x
    change π (b*c) x.val = π b (π c x.val)
    rw [map_mul,mul_apply_eq_comp]

theorem apply (h : Weights.Stable π W) (b : H) (v : W) :
    (h.restrict b v).val = π b v.val := rfl

theorem map_subtype (h : Weights.Stable π W) {S : Submodule K W}
    (hs : Weights.Stable h.restrict S) : Weights.Stable π (S.map W.subtype) := by
  rintro b _ ⟨x,hx,rfl⟩
  exact ⟨_,hs b x hx,rfl⟩

end Weights.Stable

def SimpleAction (π : Action K H V) : Prop :=
  ∀ S, Weights.Stable π S → S ≠ ⊥ → S = ⊤

theorem SimpleAction.span (h : SimpleAction π) {v : V} (hv : v ≠ 0)
    (S : Submodule K V) (hs : ∀ b, π b v ∈ S) : S = ⊤ := by
  let M := Submodule.span K (Set.range fun b => π b v)
  have hm : M = ⊤ := by
    apply h
    · intro g x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨b,rfl⟩ := hx
        exact Submodule.subset_span ⟨g*b,by dsimp only; rw [map_mul,mul_apply_eq_comp]⟩
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul _ _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
    · exact M.ne_bot_iff.mpr ⟨v,Submodule.subset_span
        ⟨1,by dsimp only; rw [map_one,one_apply_eq_self]⟩,hv⟩
  apply top_unique
  rw [← hm]
  exact Submodule.span_le.mpr (by rintro _ ⟨g,rfl⟩; exact hs g)

variable [Module.Finite K V] [Nontrivial V]

theorem minimal_stable (f : ι → Module.End K V) :
    ∃ W : Submodule K V, W ≠ ⊥ ∧ (∀ i, ∀ x ∈ W, f i x ∈ W) ∧
      ∀ S : Submodule K V, S ≤ W → S ≠ ⊥ → (∀ i, ∀ x ∈ S, f i x ∈ S) → S = W := by
  obtain ⟨W,⟨hw,hs⟩,hm⟩ := exists_minimalFor_of_wellFoundedLT
    (fun M : Submodule K V => M ≠ ⊥ ∧ ∀ i, ∀ x ∈ M, f i x ∈ M)
    (fun M => Module.finrank K M) ⟨⊤,top_ne_bot,fun _ _ _ => Submodule.mem_top⟩
  exact ⟨W,hw,hs,fun S h hs ht => Submodule.eq_of_le_of_finrank_le h
    (hm ⟨hs,ht⟩ (Submodule.finrank_mono h))⟩

theorem simple_subaction (π : Action K H V) :
    ∃ W : Submodule K V, ∃ h : Weights.Stable π W, W ≠ ⊥ ∧ SimpleAction h.restrict := by
  obtain ⟨W,hw,hs,hm⟩ := minimal_stable π
  change Weights.Stable π W at hs
  refine ⟨W,hs,hw,fun S h hn => ?_⟩
  have he : S.map W.subtype = W := by
    apply hm _ (W.map_subtype_le _) _ (hs.map_subtype h)
    obtain ⟨v,hv,hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    exact (Submodule.ne_bot_iff _).mpr ⟨v.val,⟨v,hv,rfl⟩,fun h => hv' (Subtype.ext h)⟩
  rw [← Submodule.comap_map_eq_of_injective W.injective_subtype S,he]
  exact Submodule.eq_top_iff'.mpr fun x => x.property

variable [IsAlgClosed K]

theorem eigenvector (f : Module.End K V) : ∃ (v : V) (c : K), v ≠ 0 ∧ f v = c • v := by
  obtain ⟨c,hc⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional K f
  obtain ⟨v,hv⟩ := (hasEigenvalue_iff_mem_spectrum.mpr hc).exists_hasEigenvector
  exact ⟨v,c,hv.2,hv.apply_eq_smul⟩

theorem simultaneous (f : ι → Module.End K V) (hc : ∀ i j, Commute (f i) (f j)) :
    ∃ v : V, v ≠ 0 ∧ ∀ i, ∃ c : K, f i v = c • v := by
  obtain ⟨W,hw,hs,hm⟩ := minimal_stable f
  let : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hw
  obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw
  refine ⟨v,hn,fun i => ?_⟩
  obtain ⟨x,c,hx,he⟩ := eigenvector ((f i).restrict (hs i) : Module.End K W)
  have h : W ⊓ (f i).eigenspace c = W := by
    apply hm _ inf_le_left
    · exact (Submodule.ne_bot_iff _).mpr ⟨x.val,⟨x.property,
        mem_eigenspace_iff.mpr (congrArg Subtype.val he)⟩,fun h => hx (Subtype.ext h)⟩
    · intro j y hy
      refine ⟨hs j _ hy.1,mem_eigenspace_iff.mpr ?_⟩
      rw [← mul_apply_eq_comp,(hc i j).eq,mul_apply_eq_comp,
        mem_eigenspace_iff.mp hy.2,map_smul]
  exact ⟨c,mem_eigenspace_iff.mp ((show v ∈ W ⊓ (f i).eigenspace c by rwa [h]).2)⟩

end
end CharTwo.Symbol
