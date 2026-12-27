import PhaseTwo.IsotypicProjector
import PhaseTwo.InducedHom
import PhaseTwo.GroundFiltrationRational

/-! # Rows of ground-field costandard modules on a split chart -/

namespace PhaseTwo.Isotypic
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 590000
open GroundFiltration GroundSection
variable {E B N L : Type} [Field E] [CharP E 2] [CommRing B] [Algebra E B]
    [AddCommGroup N] [Module E N] {G : AffineGroup E B}
    [Field L] [Algebra E L] [IsAlgClosed L] {F : (G.extendField L).Flag}
    {d : F.Data} {σ : (splitTorus E F.rank).Hom G.frobeniusTwist}
    {W : G.frobeniusTwist.Representation N} {m : ℤ} {c : F.P → ℕ}
    (s : Split d W m c)

def regroup :
    N ≃ₗ[E] ((i : s.support) → Fin (c i.val) → GroundSection.induced d i.val) where
  toFun x i k := s.e x ⟨i,k⟩
  invFun y := s.e.symm fun j => y j.1 j.2
  left_inv x := s.e.symm_apply_apply x
  right_inv y := by
    funext i k
    exact congrFun (s.e.apply_symm_apply (fun j => y j.1 j.2)) ⟨i,k⟩
  map_add' x y := by
    funext i k
    exact congrFun (map_add s.e x y) ⟨i,k⟩
  map_smul' a x := by
    funext i k
    exact congrFun (map_smul s.e a x) ⟨i,k⟩

theorem label_act (i : s.support) :
    ∃ V : G.frobeniusTwist.Representation (GroundSection.induced d i.val),
      V.Intertwines G.frobeniusTwist.leftRegular.rep (GroundSection.induced d i.val).subtype := by
  let j : Index s.support c := ⟨i,0,(s.positive _).mp i.property⟩
  apply G.frobeniusTwist.leftRegular.rep.induce _ (Submodule.subtype_injective _)
  intro u x
  rw [Submodule.range_subtype]
  exact s.stable j u _ x.property

def labelRep (i : s.support) :
    G.frobeniusTwist.Representation (GroundSection.induced d i.val) := (label_act s i).choose

theorem label_test (i : s.support) :
    (labelRep s i).TestMap G.frobeniusTwist.leftRegular.rep (GroundSection.induced d i.val).subtype :=
  (Representation.intertwines_test _ _ _).mp (label_act s i).choose_spec

theorem regroup_action (u : G.frobeniusTwist.Dual) (x : N) (i : s.support)
    (k : Fin (c i.val)) : regroup s (W.action u x) i k = (labelRep s i).action u (regroup s x i k) :=
  Subtype.ext ((s.act_component u x ⟨i,k⟩).symm.trans
    ((Bar.FiniteGroup.intertwines_all _ _ _).mp (label_act s i).choose_spec u _))

variable [Algebra.FiniteType E B] [CharP L 2] (red : G.Reductive) (hs : UpperField.Matches F σ)

def splitRows : Rows W (↥s.support) (fun i => ↥(GroundSection.induced d i.val)) (fun i => c i.val) where
  positive i := (s.positive _).mp i.property
  nontrivial i := InducedHom.nontrivial red hs d (s.dominant _ i.property)
  act := labelRep s
  e := regroup s
  equivariant := regroup_action s
  orth i j h := InducedHom.zero red hs d (s.dominant _ i.property) (s.dominant _ j.property)
    (label_test s i) (label_test s j) ((s.height _ i.property).trans (s.height _ j.property).symm)
    (fun e => h (Subtype.ext e))
  scalar i := InducedHom.scalar red hs d (s.dominant _ i.property) (label_test s i)

theorem split_zero (i : s.support) (x : N) :
    (splitRows s red hs).columns.p i x = 0 ↔ ∀ k, s.e x ⟨i,k⟩ = 0 :=
  (splitRows s red hs).row_eq_zero i x
end
end PhaseTwo.Isotypic
