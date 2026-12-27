import PhaseTwo.NormalOrbitApplied

/-! # Refining a split quotient back to individual costandard factors -/

noncomputable section
namespace PhaseTwo.NormalOrbit
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {E C B N L : Type} [Field E] [CommRing C] [Algebra E C]
    [AddCommGroup N] [Module E N] {G : AffineGroup E C}
    [Field L] [Algebra E L] [IsAlgClosed L] {F : (G.extendField L).Flag}
    {d : F.Data} {W : G.Representation N} {m : ℤ}
open HeightKernel Isotypic GaloisLayer

variable [CommRing B] [Algebra E B] {X : G.AlgebraAction B} {P Q : Submodule E B}
    {v : Pair X.rep P Q}
namespace Split
variable (s : Split d v.layer m)

def part (S : Finset s.support) : Submodule E B where
  carrier := {x | ∃ h : x ∈ Q, ∀ i ∉ S, s.read i (project P Q ⟨x,h⟩) = 0}
  zero_mem' := ⟨Q.zero_mem,fun i _ => by
    change s.read i (project P Q 0) = 0
    rw [map_zero,map_zero]⟩
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    refine ⟨Q.add_mem hx hy,fun i hi => ?_⟩
    change s.read i (project P Q (⟨x,hx⟩+⟨y,hy⟩)) = 0
    rw [map_add,map_add,hx' i hi,hy' i hi,add_zero]
  smul_mem' := by
    rintro c x ⟨hx,hx'⟩
    refine ⟨Q.smul_mem c hx,fun i hi => ?_⟩
    change s.read i (project P Q (c • (⟨x,hx⟩ : Q))) = 0
    rw [map_smul,map_smul,hx' i hi,smul_zero]

theorem part_le (S : Finset s.support) : s.part S ≤ Q := fun _ hx => hx.choose

theorem part_empty (h : P ≤ Q) : s.part ∅ = P := by
  apply Submodule.ext
  intro x
  constructor
  · rintro ⟨hx,hu⟩
    exact (project_zero (⟨x,hx⟩ : Q)).mp (s.read_ext fun i =>
      (hu _ (Finset.notMem_empty i)).trans (map_zero _).symm)
  intro hx
  exact ⟨h hx,fun i _ => by rw [(project_zero _).mpr hx,map_zero]⟩

theorem part_all : s.part Finset.univ = Q := by
  apply le_antisymm (s.part_le _)
  exact fun _ hx => ⟨hx,fun i hi => (hi (Finset.mem_univ i)).elim⟩

theorem part_stable (S : Finset s.support) : X.rep.CoeffStable (s.part S) := by
  rintro u x ⟨hx,hu⟩
  let y : Q := ⟨x,hx⟩
  rw [show X.rep.action u x = (v.level.action u y).val from (v.act_level u y).symm]
  refine ⟨(v.level.action u y).property,fun i hi => ?_⟩
  change s.read i (project P Q (v.level.action u y)) = 0
  rw [← v.act_project,s.read_action,show s.read i (project P Q y) = 0 from hu i hi,map_zero]

def partFactor {i : s.support} {S : Finset s.support} (hi : i ∉ S) :
    GaloisFiltration.Factor X.rep G.leftRegular.rep (s.part S) (s.part (insert i S))
      (NormalSplit.induced d i.val.val) where
  le := fun _ ⟨hx,h⟩ => ⟨hx,fun j hj => h j (fun ht => hj (Finset.mem_insert_of_mem ht))⟩
  stable := s.part_stable _
  map := (s.read i).comp ((project P Q).comp (Submodule.inclusion (s.part_le _)))
  onto z := by
    obtain ⟨x,h⟩ := s.read_onto (Pi.single i z)
    obtain ⟨y,rfl⟩ := project_onto P Q x
    have hy : y.val ∈ s.part (insert i S) := ⟨y.property,fun j hj => (h j).trans
      (Pi.single_eq_of_ne (fun e : j = i => hj (Finset.mem_insert.mpr (Or.inl e))) _)⟩
    exact ⟨⟨y.val,hy⟩,(h i).trans (Pi.single_eq_same _ _)⟩
  ker x := by
    obtain ⟨hx,h⟩ := x.property
    refine ⟨fun he => ⟨hx,fun j hj => ?_⟩,fun h => h.choose_spec i hi⟩
    by_cases e : j = i
    · subst j
      exact he
    exact h j (fun h' => (Finset.mem_insert.mp h').elim e hj)
  act u x := by
    let y : Q := ⟨x.val,s.part_le _ x.property⟩
    have h := (Bar.FiniteGroup.intertwines_all _ _ _).mp
      ((Representation.intertwines_test _ _ _).mpr (s.test i)) u (s.read i (project P Q y))
    refine Eq.trans ?_ h.symm
    apply congrArg Subtype.val
    rw [← s.read_action, v.act_project]
    apply congrArg (s.read i)
    apply congrArg (project P Q)
    exact Subtype.ext (v.act_level u y).symm

include s in
theorem series (h : P ≤ Q) : CharTwo.Chain (NormalSplit.Step d X) P Q := by
  suffices ∀ S : Finset s.support, CharTwo.Chain (NormalSplit.Step d X) (s.part ∅) (s.part S) by
    simpa only [s.part_empty h,s.part_all] using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact CharTwo.Chain.refl _
  | @insert i S hi ih =>
    exact ih.snoc (Or.inr ⟨i.val.val,i.val.property.2,⟨s.partFactor hi⟩⟩)

end Split
end PhaseTwo.NormalOrbit
