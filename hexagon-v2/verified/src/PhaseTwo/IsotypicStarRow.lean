import PhaseTwo.IsotypicStarWeight
import PhaseTwo.IsotypicSplit

/-! # Highest weights of complete rows with arbitrary multiplicity -/
namespace PhaseTwo.IsotypicStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 700000

open GroundFiltration Isotypic
variable {E B N L : Type} [Field E] [CharP E 2] [CommRing B] [Algebra E B]
    [AddCommGroup N] [Module E N] {G : AffineGroup E B}
    [Field L] [Algebra E L] [IsAlgClosed L] {F : (G.extendField L).Flag}
    {d : F.Data} {ρ : (splitTorus E F.rank).Hom G.frobeniusTwist}
    {W : G.frobeniusTwist.Representation N} {m : ℤ} {c : F.P → ℕ}
    (s : Split d W m c)


def entry (i : s.support) (k : Fin (c i.val)) : N →ₗ[E] GroundSection.induced d i.val :=
  (LinearMap.proj (φ := fun j : Index s.support c => ↥(GroundSection.induced d j.1.val))
    ⟨i,k⟩).comp s.e.toLinearMap

theorem entry_apply (i : s.support) (k : Fin (c i.val)) (x : N) : entry s i k x = s.e x ⟨i,k⟩ :=
  rfl

theorem entry_test (i : s.support) (k : Fin (c i.val)) (g : (G.extendField L).Point L)
    (x : L ⊗[E] N) : (entry s i k).baseChange L (test W L g x) =
      test (labelRep s i) L g ((entry s i k).baseChange L x) := by
  have h : W.Intertwines (labelRep s i) (entry s i k) :=
    (Bar.FiniteGroup.intertwines_all _ _ _).mpr fun u y => (regroup_action s u y i k).symm
  exact ((Representation.intertwines_test _ _ _).mp h L _ x).symm

theorem entry_ext {x y : L ⊗[E] N}
    (he : ∀ i k, (entry s i k).baseChange L x = (entry s i k).baseChange L y) : x = y := by
  apply CharTwo.slice_ext
  intro f
  apply s.e.injective
  funext j
  exact (CharTwo.slice_natural f (entry s j.1 j.2) x).trans
    ((congrArg (CharTwo.slice f) (he j.1 j.2)).trans
      (CharTwo.slice_natural f (entry s j.1 j.2) y).symm)

def Row (i : s.support) (x : L ⊗[E] N) : Prop :=
  ∀ j, j ≠ i → ∀ k, (entry s j k).baseChange L x = 0

theorem row_test {i : s.support} {x : L ⊗[E] N} (hx : Row s i x)
    (g : (G.extendField L).Point L) : Row s i (test W L g x) := by
  intro j h k
  rw [entry_test,hx j h k,map_zero]

theorem entry_of_row {i : s.support} {x : L ⊗[E] N} (hx : Row s i x)
    (hn : x ≠ 0) : ∃ k, (entry s i k).baseChange L x ≠ 0 := by
  by_contra! h
  apply hn
  apply entry_ext s
  intro j k
  rw [map_zero]
  by_cases hj : j = i
  · subst j; exact h k
  exact hx j hj k

variable [Algebra.FiniteType E B] [CharP L 2] (red : G.Reductive) (hs : UpperField.Matches F ρ)
include red hs

theorem row_top {i : s.support} {x : L ⊗[E] N} (hx : Row s i x)
    (hn : x ≠ 0) {a : F.P} (he : Weight W F a x) (hh : m ≤ d.height a) : a = i.val := by
  obtain ⟨k,hk⟩ := entry_of_row s hx hn
  apply induced_top red hs (label_test s i) hk _ ((s.height _ i.property).trans_le hh)
  intro t
  rw [← entry_test,he,map_smul]

theorem row_highest (i : s.support) :
    ∃ x : L ⊗[E] N, Row s i x ∧ x ≠ 0 ∧ Weight W F i.val x := by
  let r := splitRows s red hs
  let k : Fin (c i.val) := ⟨0,(s.positive i.val).mp i.property⟩
  obtain ⟨x,hx,hw⟩ := induced_highest red hs (label_test s i) (s.dominant _ i.property)
  let f := r.put i k
  have hf : (labelRep s i).Intertwines W f :=
    (Bar.FiniteGroup.intertwines_all _ _ _).mpr (r.put_action i k)
  refine ⟨f.baseChange L x,?_,?_,?_⟩
  · intro j hj l
    have hz : (entry s j l).comp f = 0 := LinearMap.ext (r.read_other hj l k)
    rw [← LinearMap.comp_apply,← LinearMap.baseChange_comp,hz,
      LinearMap.baseChange_zero,LinearMap.zero_apply]
  · intro hz
    have hp : (entry s i k).comp f = LinearMap.id := LinearMap.ext (r.read_put i k)
    have h := congrArg ((entry s i k).baseChange L) hz
    rw [← LinearMap.comp_apply,← LinearMap.baseChange_comp,hp,LinearMap.baseChange_id,
      LinearMap.id_apply,map_zero] at h
    exact hx h
  intro t
  rw [test_apply,(Representation.intertwines_test _ _ _).mp hf,← test_apply,hw,map_smul]

end
end PhaseTwo.IsotypicStar
