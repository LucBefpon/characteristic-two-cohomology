import PhaseTwo.NormalOrbitStarWeight

/-! # Geometric weight tests in a split layer -/

noncomputable section
namespace PhaseTwo.NormalOrbit
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {E C N L : Type} [Field E] [CommRing C] [Algebra E C]
    [AddCommGroup N] [Module E N] {G : AffineGroup E C}
    [Field L] [Algebra E L] [IsAlgClosed L] {F : (G.extendField L).Flag}
    {d : F.Data} {W : G.Representation N} {m : ℤ}
open HeightKernel Isotypic GaloisLayer NormalSplit

variable {ρ : (splitTorus E F.rank).Hom G} (s : Split d W m)

theorem entry_test (i : s.support) (g : (G.extendField L).Point L)
    (x : L ⊗[E] N) : (s.read i).baseChange L (test W L g x) =
      test (s.cells.act i) L g ((s.read i).baseChange L x) := by
  have h : W.Intertwines (s.cells.act i) (s.read i) :=
    (Bar.FiniteGroup.intertwines_all _ _ _).mpr fun u y => (s.read_action u y i).symm
  exact ((Representation.intertwines_test _ _ _).mp h L _ x).symm

theorem entry_ext {x y : L ⊗[E] N}
    (he : ∀ i, (s.read i).baseChange L x = (s.read i).baseChange L y) : x = y := by
  apply CharTwo.slice_ext
  intro f
  apply s.read_ext
  intro i
  exact (CharTwo.slice_natural f (s.read i) x).trans
    ((congrArg (CharTwo.slice f) (he i)).trans (CharTwo.slice_natural f (s.read i) y).symm)

def Row (i : s.support) (x : L ⊗[E] N) : Prop :=
  ∀ j, j ≠ i → (s.read j).baseChange L x = 0

theorem row_test {i : s.support} {x : L ⊗[E] N} (hx : Row s i x)
    (g : (G.extendField L).Point L) : Row s i (test W L g x) := by
  intro j h
  rw [entry_test,hx j h,map_zero]

theorem entry_of_row {i : s.support} {x : L ⊗[E] N} (hx : Row s i x)
    (hn : x ≠ 0) : (s.read i).baseChange L x ≠ 0 := by
  intro h
  apply hn
  apply entry_ext s
  intro j
  rw [map_zero]
  by_cases hj : j = i
  · subst j
    exact h
  exact hx j hj

variable [Algebra.FiniteType E C] [CharP L 2] (red : G.Reductive)
    (hs : ∀ t, (ρ.scalarExtension L).point (UpperField.parameter E t) = F.T.τ t)
include red hs

theorem row_top {i : s.support} {x : L ⊗[E] N} (hx : Row s i x)
    (hn : x ≠ 0) {b : F.P} (he : Weight W F b x) (hh : m ≤ d.height b) : b = i.val.val := by
  apply induced_top red hs (s.test i) (entry_of_row s hx hn) _
    ((s.height _ i.property).trans_le hh)
  intro t
  rw [← entry_test,he,map_smul]

theorem row_highest (i : s.support) :
    ∃ x : L ⊗[E] N, Row s i x ∧ x ≠ 0 ∧ Weight W F i.val.val x := by
  obtain ⟨x,hx,hw⟩ := induced_highest red hs (s.test i) i.val.property.2
  let f := s.cells.put i 0
  have hf : (s.cells.act i).Intertwines W f :=
    (Bar.FiniteGroup.intertwines_all _ _ _).mpr (s.cells.put_action i 0)
  refine ⟨f.baseChange L x,?_,?_,?_⟩
  · intro j hj
    have hz : (s.read j).comp f = 0 := LinearMap.ext (s.cells.read_other hj 0 0)
    rw [← LinearMap.comp_apply,← LinearMap.baseChange_comp,hz,
      LinearMap.baseChange_zero,LinearMap.zero_apply]
  · intro hz
    have hp : (s.read i).comp f = LinearMap.id := LinearMap.ext (s.cells.read_put i 0)
    have h := congrArg ((s.read i).baseChange L) hz
    rw [← LinearMap.comp_apply,← LinearMap.baseChange_comp,hp,LinearMap.baseChange_id,
      LinearMap.id_apply,map_zero] at h
    exact hx h
  intro t
  rw [test_apply,(Representation.intertwines_test _ _ _).mp hf,← test_apply,hw,map_smul]

end PhaseTwo.NormalOrbit
