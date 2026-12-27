import PhaseTwo.IsotypicStarRow

/-! # Reconstructing a geometric isotypic cell from its individual copies -/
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

variable [Algebra.FiniteType E B] [CharP L 2] (red : G.Reductive) (hs : UpperField.Matches F ρ)

def insert (i : s.support) (k : Fin (c i.val)) :
    GroundSection.induced d i.val →ₗ[E] N := (splitRows s red hs).put i k

theorem insert_test (i : s.support) (k : Fin (c i.val)) (y : (G.extendField L).Point L)
    (x : L ⊗[E] GroundSection.induced d i.val) :
    (insert s red hs i k).baseChange L (test (labelRep s i) L y x) =
      test W L y ((insert s red hs i k).baseChange L x) := by
  have h : (labelRep s i).Intertwines W (insert s red hs i k) :=
    (Bar.FiniteGroup.intertwines_all _ _ _).mpr ((splitRows s red hs).put_action i k)
  exact ((Representation.intertwines_test _ _ _).mp h L _ x).symm

theorem entry_insert (i : s.support) (k : Fin (c i.val))
    (x : L ⊗[E] GroundSection.induced d i.val) :
    (entry s i k).baseChange L ((insert s red hs i k).baseChange L x) = x := by
  have h : (entry s i k).comp (insert s red hs i k) = LinearMap.id :=
    LinearMap.ext ((splitRows s red hs).read_put i k)
  rw [← LinearMap.comp_apply,← LinearMap.baseChange_comp,h,LinearMap.baseChange_id]
  rfl

theorem entry_insert_away {i j : s.support} (h : i ≠ j) (k : Fin (c i.val))
    (l : Fin (c j.val)) (x : L ⊗[E] GroundSection.induced d j.val) :
    (entry s i k).baseChange L ((insert s red hs j l).baseChange L x) = 0 := by
  have e : (entry s i k).comp (insert s red hs j l) = 0 :=
    LinearMap.ext ((splitRows s red hs).read_other h k l)
  rw [← LinearMap.comp_apply,← LinearMap.baseChange_comp,e,LinearMap.baseChange_zero]
  rfl

theorem entry_insert_ne {i : s.support} {k l : Fin (c i.val)} (h : k ≠ l)
    (x : L ⊗[E] GroundSection.induced d i.val) :
    (entry s i k).baseChange L ((insert s red hs i l).baseChange L x) = 0 := by
  have e : (entry s i k).comp (insert s red hs i l) = 0 :=
    LinearMap.ext ((splitRows s red hs).read_ne h)
  rw [← LinearMap.comp_apply,← LinearMap.baseChange_comp,e,LinearMap.baseChange_zero]
  rfl

theorem row_total {i : s.support} {x : L ⊗[E] N} (hx : Row s i x) :
    ∑ k, (insert s red hs i k).baseChange L ((entry s i k).baseChange L x) = x := by
  apply entry_ext s
  intro j l
  rw [map_sum]
  by_cases h : j = i
  · subst j
    rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ _),entry_insert]
    exact fun _ _ hk => entry_insert_ne s red hs hk.symm _
  rw [hx j h l]
  exact Finset.sum_eq_zero fun _ _ => entry_insert_away s red hs h l _ _

end
end PhaseTwo.IsotypicStar
