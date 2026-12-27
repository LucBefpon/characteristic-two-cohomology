import CharTwo.PBWPairing
import CharTwo.Nullcone
import CharTwo.BarComparison

/-!
# Restricted PBW inside the distribution algebra of the first kernel

Triangularity implies linear independence. Evaluation on square-free
monomials gives the reverse dimension bound. The proof includes the case
of empty tangent basis.
-/
namespace CharTwo.AffineGroup
open CharTwo.Bar
noncomputable section
set_option autoImplicit false

variable {K A ι : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}

namespace Parameters
variable {b : Module.Basis ι K G.lie} (p : G.Parameters b) [LinearOrder ι]
  (v : ι → Bar.augmentationIdeal (Dual.augmentation G)) (hv : ∀ i, (v i).val = (b i).val)

include hv in
theorem word_pair (a d : Block ι) (h : a.letters.length ≤ d.letters.length) :
    p.evaluations (Bar.word v a) d = if a = d then 1 else 0 := by
  change (Bar.word v a).val.lin (p.mono d.letters.toFinset) = _
  rw [word_augmentationIdeal, show (fun i => (v i).val) = (fun i => (b i).val) from funext hv]
  change (products b a.letters).lin _ = _
  rw [p.pairing a.letters a.sorted.nodup _ (by rw [List.toFinset_card_of_nodup d.sorted.nodup]; exact h)]
  have he : a.letters.toFinset = d.letters.toFinset ↔ a = d :=
    ⟨fun h => (Block.equivFinset ι).injective (Subtype.ext h), by rintro rfl; rfl⟩
  simp only [he]

variable [Fintype ι]

include p hv in
theorem word_independent : LinearIndependent K (Bar.word v) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc a
  by_contra h
  let s := Finset.univ.filter (fun i => c i ≠ 0)
  have hs : s.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  obtain ⟨d, hd, hmax⟩ := s.exists_max_image (fun i => i.letters.length) hs
  have hzero := congrArg (fun x => p.evaluations x d) hc
  change p.evaluations (∑ i, c i • Bar.word v i) d = p.evaluations 0 d at hzero
  rw [map_sum, map_zero, Finset.sum_apply, Pi.zero_apply, Finset.sum_eq_single_of_mem d
    (Finset.mem_univ d)] at hzero
  · rw [map_smul, Pi.smul_apply, p.word_pair v hv d d le_rfl, ite_eq_left rfl,
      smul_eq_mul, mul_one] at hzero
    exact (Finset.mem_filter.mp hd).2 hzero
  · intro i hi hne
    by_cases hci : c i = 0
    · rw [hci, zero_smul, map_zero, Pi.zero_apply]
    have hil := hmax i (Finset.mem_filter.mpr ⟨hi, hci⟩)
    rw [map_smul, Pi.smul_apply, p.word_pair v hv i d hil, ite_eq_right hne, smul_zero]

variable [Module.Finite K A] (hsq : ∀ x ∈ G.m, x ^ 2 = 0)

include hv in
def orderedBasis : Module.Basis (Block ι) K (Bar.augmentationIdeal (Dual.augmentation G)) :=
  Module.Basis.mk (p.word_independent v hv) (by
    let := Module.Finite.of_injective p.evaluations (p.evaluations_injective hsq)
    have ind := p.word_independent v hv
    apply le_of_eq
    symm
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card ind]
    exact le_antisymm ind.fintype_card_le_finrank (p.aug_bound hsq))

@[simp] theorem orderedBasis_apply (a : Block ι) : p.orderedBasis v hv hsq a = Bar.word v a :=
  Module.Basis.mk_apply _ _ _

end Parameters

variable [CharP K 2] [Algebra.FiniteType K A] (G)

omit [Algebra.FiniteType K A] in
theorem square_zero_first (x : G.First) (hx : x ∈ G.firstGroup.m) : x ^ 2 = 0 := by
  change G.firstCounit x = 0 at hx
  rw [G.first_sq, hx, pow_two, zero_mul, map_zero]

/-- Ordered primitive words are a basis of the actual augmentation ideal.
This is the PBW input for the diagonal comparison, with the empty word
removed in the normalized complex. -/
def pbwOf [LinearOrder ι] [Fintype ι] (b : Module.Basis ι K G.lie) :
    Bar.PBW.Presentation K (G.modelOf b).v := by
  let := G.finite_first
  let b' := b.map G.firstTangent.symm
  let p := G.firstGroup.parameters b'
  have h : ∀ i, ((G.modelOf b).v i).val = (b' i).val := by
    intro i
    rw [show b' = b.map G.firstTangent.symm from rfl, Module.Basis.map_apply]
    rfl
  exact {
    square := (G.modelOf b).square_span
    bracket := (G.modelOf b).bracket_span
    basis := p.orderedBasis _ h G.square_zero_first
    on_basis := fun a => p.orderedBasis_apply _ h G.square_zero_first a }

def pbw : Bar.PBW.Presentation K G.model.v := G.pbwOf G.lieBasis

end
end CharTwo.AffineGroup
