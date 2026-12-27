import PhaseTwo.GroundFiltrationCut

/-! # Refining a split layer by one induced module at each step -/

namespace PhaseTwo.GroundFiltration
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
open GroundSection HeightKernel
variable {P Q T : Submodule K M} {μ : F.P}
variable {a : Pair V P Q} {m : ℤ} {c : F.P → ℕ} (s : Split d a.layer m c)
namespace Split
open scoped Classical


def next (U : Finset (Index s.support c)) (j : Index s.support c) (hj : j ∉ U) :
    Factor d V (s.cut U) (s.cut (insert j U)) j.1.val where
  le := s.cut_mono (Finset.subset_insert _ _)
  stable := s.cut_stable _
  dominant := s.dominant _ j.1.property
  q := (LinearMap.proj j).comp (s.rows.comp (Submodule.inclusion (s.cut_le _)))
  onto := by
    intro z
    let f : Block d s.support c := Pi.single j z
    obtain ⟨x,hx⟩ := s.rows_onto f
    have hm : x.val ∈ s.cut (insert j U) := by
      refine ⟨x.property,fun k hk => ?_⟩
      change s.rows x k = 0
      rw [hx,show f = Pi.single j z from rfl,Pi.single_eq_of_ne (fun he => hk (Finset.mem_insert.mpr (Or.inl he)))]
    refine ⟨⟨x.val,hm⟩,?_⟩
    change s.rows x j = z
    rw [hx,show f = Pi.single j z from rfl,Pi.single_eq_same]
  ker := by
    intro x
    obtain ⟨hx,ha⟩ := x.property
    change s.rows ⟨x.val,hx⟩ j = 0 ↔ _
    constructor
    · intro hz
      refine ⟨hx,fun k hk => ?_⟩
      by_cases h : k = j
      · subst k
        exact hz
      exact ha k (fun he => (Finset.mem_insert.mp he).elim h hk)
    rintro ⟨_,hb⟩
    exact hb j hj
  act := by
    intro u x
    let y := Submodule.inclusion (s.cut_le (insert j U)) x
    have he : (⟨V.action u x.val,s.cut_le _ (s.cut_stable _ u _ x.property)⟩ : Q) =
        a.level.action u y := Subtype.ext (a.act_level u y).symm
    exact (congrArg (fun q => (s.rows q j).val) he).trans (s.rows_action j u y)

include s in
theorem series (hle : P ≤ Q) : Series d V P Q := by
  suffices ∀ U : Finset (Index s.support c), Series d V P (s.cut U) by
    simpa only [s.cut_all] using this Finset.univ
  intro U
  induction U using Finset.induction_on with
  | empty =>
    rw [s.cut_empty hle]
    exact CharTwo.Chain.refl _
  | @insert j U hj ih =>
    let t := s.next U j hj
    exact ih.snoc ⟨t.le,t.stable,Or.inr ⟨_,⟨t⟩⟩⟩

end Split

end
end PhaseTwo.GroundFiltration
