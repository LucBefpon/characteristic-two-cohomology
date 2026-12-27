import PhaseTwo.GroundSectionModel
import PhaseTwo.HeightCartan
import CharTwo.IndexedLift

/-! # The geometric presentation supplies the required rational height projections -/
namespace PhaseTwo.GroundSection
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K A R : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A}
    {L S : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    [CommRing S] [Algebra L S] {F : (G.extendField L).Flag} {d : F.Data}
    {e : R →+* S} {X : G.frobeniusTwist.AlgebraAction R}
    {Y : (G.extendField L).AlgebraAction S}
open CohomologyHeight HeightGraded
variable [Algebra.FiniteType K A] {U : Increasing K R} {V : Increasing L S}
    {P : G.frobeniusTwist.AlgebraAction U.Gr} {Q : (G.extendField L).AlgebraAction V.Gr}
    {s : (G.extendField L).Smooth} {D : ℕ → Submodule L V.Gr}
    (b : Base U V e) (p : Presentation s d Q V.grade D)

def chart : V.Gr ≃+* d.Cartan := (Untwist.of L _).trans p.equiv.toRingEquiv

omit [CharP K 2] in
theorem chart_row (m : ℤ) (z : V.Gr) :
    chart p z ∈ d.cartanPiece d.height m ↔ z ∈ V.grade m := p.row m _

omit [CharP K 2] in
theorem chart_component (m : ℤ) (i : d.Λ) (hi : d.height i.val = m) (z : V.Gr) :
    (chart p (V.component m z)).val.coeff i = (chart p z).val.coeff i := by
  induction z using V.induction with
  | zero => rw [map_zero]
  | add x y hx hy =>
    rw [map_add,map_add,map_add,Subalgebra.coe_add,Subalgebra.coe_add,
      AddMonoidAlgebra.coeff_add,AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply,Finsupp.add_apply,hx,hy]
  | hom n x =>
    by_cases h : m = n
    · rw [h,V.component_term]
    rw [V.component_other h,map_zero,Subalgebra.coe_zero,AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply]
    exact ((chart_row p n _).mpr (show V.term n x ∈ V.grade n from ⟨x,rfl⟩)
      i (hi ▸ h)).symm

def fromPresentation (D₀ : d.SectionData) (u : UpperField.Geometric P Q b.theta) :
    Model d P Q b.theta where
  data := D₀
  geo := u
  E := chart p
  scalar c z := by
    change p.equiv (Untwist.of L _ (c^2 • z)) = c • p.equiv (Untwist.of L _ z)
    rw [← Untwist.smul_of,map_smul]
  translate g z i y := by
    have he := AlgebraAction.Equivariant.on_act p.rational.forward g (Untwist.of L _ z)
    change p.action.act g (p.equiv (Untwist.of L _ z)) =
      p.equiv ((Q.untwist s p.factor).act g (Untwist.of L _ z)) at he
    rw [Q.untwist_act,Untwist.val_of] at he
    change (p.equiv (Untwist.of L _ (Q.act g z))).val.coeff i y = _
    rw [← he,p.translation]
    rfl
  layer x m := by
    refine ⟨U.component m x,?_,fun i hi => ?_⟩
    · rw [b.theta_component,chart_row]
      obtain ⟨a,ha⟩ := V.proj_surjective (b.theta x)
      rw [← ha]
      exact ⟨V.toIndexedAlgebra.component m a,rfl⟩
    rw [b.theta_component,chart_component p m i hi]

end
end PhaseTwo.GroundSection
