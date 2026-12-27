import CharTwo.LocalConjugation
import Mathlib.LinearAlgebra.Trace

/-!
# A rank-one operator in the span of a simple matrix group

Choose a nonzero matrix of minimum rank in the span of the group.
Compressing any group element to its image gives a scalar, since
subtracting an eigenvalue would otherwise reduce that rank.
Simplicity forces the image to be a line. This is the part of the
matrix density theorem needed for the trace argument.
-/
namespace CharTwo.Symbol
open Module.End
noncomputable section
set_option autoImplicit false

variable {K V H : Type} [Field K] [AddCommGroup V] [Module K V] [Group H]
    (π : Action K H V)

def matrixSpan := Submodule.span K (Set.range π)

theorem matrixSpan_mem (g : H) : π g ∈ matrixSpan π := Submodule.subset_span ⟨g,rfl⟩

theorem matrixSpan_mul {f g : Module.End K V} (hf : f ∈ matrixSpan π) (hg : g ∈ matrixSpan π) :
    f*g ∈ matrixSpan π := by
  have h (b : H) : π b * g ∈ matrixSpan π := by
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a,rfl⟩ := hx
      rw [← map_mul]
      exact matrixSpan_mem π _
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul c _ _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
  induction hf using Submodule.span_induction with
  | mem x hx => obtain ⟨b,rfl⟩ := hx; exact h b
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul c _ _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

variable [IsAlgClosed K] [Module.Finite K V] [Nontrivial V]

private theorem minimum_rank :
    ∃ f ∈ matrixSpan π, f ≠ 0 ∧ ∀ b : H, ∃ c : K, f * π b * f = c • f := by
  obtain ⟨f,⟨hf,hn⟩,hm⟩ := exists_minimalFor_of_wellFoundedLT
    (fun f : Module.End K V => f ∈ matrixSpan π ∧ f ≠ 0)
    (fun f => Module.finrank K f.range) ⟨π 1,matrixSpan_mem _ _,by rw [map_one];exact one_ne_zero⟩
  let W := f.range
  let : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr (mt LinearMap.range_eq_bot.mp hn)
  refine ⟨f,hf,hn,fun b => ?_⟩
  let u : Module.End K W := f.rangeRestrict.comp ((π b).comp W.subtype)
  obtain ⟨v,c,hv,he⟩ := eigenvector u
  refine ⟨c,sub_eq_zero.mp ?_⟩
  let g := f * π b * f - c • f
  have hg : g ∈ matrixSpan π := (matrixSpan π).sub_mem
    (matrixSpan_mul π (matrixSpan_mul π hf (matrixSpan_mem _ _)) hf) ((matrixSpan π).smul_mem _ hf)
  have hle : g.range ≤ W := by
    rintro _ ⟨x,rfl⟩
    exact W.sub_mem ⟨π b (f x),rfl⟩ (W.smul_mem c ⟨x,rfl⟩)
  by_contra hh
  have hr : g.range = W := Submodule.eq_of_le_of_finrank_le hle
    (hm ⟨hg,hh⟩ (Submodule.finrank_mono hle))
  have sur : Function.Surjective (u - c • 1 : Module.End K W) := by
    intro w
    obtain ⟨x,hx⟩ := LinearMap.mem_range.mp (show w.val ∈ g.range by rw [hr];exact w.property)
    exact ⟨f.rangeRestrict x,Subtype.ext hx⟩
  apply hv
  apply LinearMap.injective_iff_surjective.mpr sur
  rw [LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,he,sub_self,map_zero]

variable {π}

theorem SimpleAction.rank_one (hs : SimpleAction π) :
    ∃ (v : V) (e : V →ₗ[K] K), v ≠ 0 ∧ e ≠ 0 ∧ e.smulRight v ∈ matrixSpan π := by
  obtain ⟨f,hf,hn,he⟩ := minimum_rank π
  obtain ⟨x,hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra! h
    exact hn (LinearMap.ext h)
  let v := f x
  have heq : (Submodule.span K {v}).comap f = ⊤ := by
    apply hs.span hx
    intro b
    obtain ⟨c,hc⟩ := he b
    exact Submodule.mem_span_singleton.mpr ⟨c,(LinearMap.congr_fun hc x).symm⟩
  obtain ⟨e,he'⟩ := Module.Projective.exists_dual_ne_zero K (show v ≠ 0 from hx)
  let l : V →ₗ[K] K := (e v)⁻¹ • e.comp f
  have hl : l.smulRight v = f := by
    apply LinearMap.ext
    intro y
    have hy : f y ∈ Submodule.span K {v} :=
      show y ∈ (Submodule.span K {v}).comap f by rw [heq];exact Submodule.mem_top
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hy
    rw [LinearMap.smulRight_apply]
    change ((e v)⁻¹ * e (f y)) • v = f y
    rw [← hc,map_smul,smul_eq_mul,mul_comm c,inv_mul_cancel_left₀ he']
  refine ⟨v,l,hx,fun h => hn ?_,hl ▸ hf⟩
  rw [← hl,h]
  exact LinearMap.ext fun x => by rw [LinearMap.smulRight_apply,LinearMap.zero_apply,zero_smul,
    LinearMap.zero_apply]

end
end CharTwo.Symbol
