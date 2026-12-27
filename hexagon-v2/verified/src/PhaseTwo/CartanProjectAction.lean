import PhaseTwo.CartanProject
import CharTwo.CharacterSeries

/-! # Rationality and the two gradings of the section projections -/
namespace PhaseTwo.WeightBlock
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice GroundSection
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {F : (G.extendField L).Flag} {d : F.Data}
    {R : Type} [CommRing R] [Algebra K R]
    {X : G.frobeniusTwist.AlgebraAction R}
    {J : ℤ → Submodule K R} {P : ℕ → Submodule K R}
    (p : Isomorphism d X J P)

theorem read_action (i : d.Λ) (v : G.frobeniusTwist.Dual) (x : R) :
    read d i (p.equiv (X.rep.action v x)) =
      G.frobeniusTwist.leftRegular.rep.action v (read d i (p.equiv x)) := by
  exact (congrArg (read d i) (AlgebraAction.Equivariant.on_rep p.rational.forward v x).symm).trans
    ((Bar.FiniteGroup.intertwines_all _ _ _).mp (p.translation i) v (p.equiv x)).symm

theorem rational (i : d.Λ) :
    X.rep.Intertwines X.rep (project p i) := by
  apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
  intro v x
  apply read_ext p
  intro j
  by_cases h : j = i
  · rw [h,read_action,at_index,at_index,read_action]
  rw [read_action,away p h,map_zero,away p h]

theorem layer (i : d.Λ) (x : R) :
    project p i x ∈ J (d.height i.val) := by
  apply (p.row _ _).mp
  intro j hj
  exact away p (fun h => hj (congrArg (fun k : d.Λ => d.height k.val) h)) x

theorem height (i : d.Λ) (m : ℤ) (x : R) (hx : x ∈ J m) : project p i x ∈ J m := by
  apply (p.row _ _).mp
  intro j hj
  by_cases h : j = i
  · subst j
    rw [at_index]
    exact (p.row m x).mpr hx _ hj
  exact away p h x

theorem degree (i : d.Λ) (q : ℕ) (x : R) (hx : x ∈ P q) : project p i x ∈ P q := by
  apply (p.degree _ _).mp
  intro j hj
  by_cases h : j = i
  · subst j
    rw [at_index]
    exact (p.degree q x).mpr hx _ hj
  exact away p h x

theorem row_iff (m : ℤ) (x : R) :
    x ∈ J m ↔ ∀ i : d.Λ, d.height i.val ≠ m → project p i x = 0 := by
  rw [← p.row]
  refine ⟨fun hx i hi => ?_,fun hx i hi => ?_⟩
  · apply p.equiv.injective
    rw [equiv_project,show (family d).component i (p.equiv x) = 0 from Subtype.ext (hx i hi),
      map_zero,map_zero]
  rw [← at_index p i x,hx i hi,map_zero,map_zero]

theorem degree_iff (q : ℕ) (x : R) :
    x ∈ P q ↔ ∀ i : d.Λ, d.degree i.val ≠ (q : ℤ) → project p i x = 0 := by
  rw [← p.degree]
  refine ⟨fun hx i hi => ?_,fun hx i hi => ?_⟩
  · apply p.equiv.injective
    rw [equiv_project,show (family d).component i (p.equiv x) = 0 from Subtype.ext (hx i hi),
      map_zero,map_zero]
  rw [← at_index p i x,hx i hi,map_zero,map_zero]

theorem column [Algebra.FiniteType K A] (red : G.Reductive) (i : d.Λ) (x : R) :
    project p i x ∈ P (d.charDegree i) := by
  apply (p.degree _ _).mp
  intro j hj
  rw [d.charDegree_eq (red.extendField L) i] at hj
  exact away p (fun h => hj (congrArg (fun k : d.Λ => d.degree k.val) h)) x

end
end PhaseTwo.WeightBlock
