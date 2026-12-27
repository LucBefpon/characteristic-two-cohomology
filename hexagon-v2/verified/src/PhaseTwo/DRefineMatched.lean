import PhaseTwo.DRefineTower

/-! # Comparison over unrelated algebraically closed extensions -/

namespace PhaseTwo.DRefine
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.ExtensionA204.IntegrationDischarge CharTwo.ExtensionA204.ChowObstruction
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.TheoremD CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.AstraSprint.Orbit CharTwo.PhaseTwo.AC
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep
open _root_.PhaseTwo.Criteria _root_.PhaseTwo.DerivedCover
set_option autoImplicit false
set_option maxHeartbeats 560000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
open _root_.PhaseTwo.HeightConjugate
variable {M L : Type} [Field M] [Field L] [Algebra K M] [Algebra K L]
    [IsAlgClosed M] [IsAlgClosed L] {F : (G.extendField M).Flag}
    {J : (G.extendField L).Flag}


theorem from_closure (red : G.Reductive) {P : (G.extendField (AlgebraicClosure K)).Flag}
    (d : P.Data) (b : J.Data) :
    (∃ e : Node d ≃ Node b, ∀ i j, cartan b (e i) (e j) = cartan d i j) ∧
      (TypeAC d ↔ TypeAC b) := by
  let E := AlgebraicClosure K
  let i : E →ₐ[K] L := IsAlgClosed.lift
  let : Algebra E L := i.toRingHom.toAlgebra
  let : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq fun k => (i.commutes k).symm
  exact tower_equivalence red d b

/-- Either datum can be chosen without any compatibility of the tori, Borels,
fields, or the two algebra structures on the geometric fibers. -/
theorem absolute_match (red : G.Reductive) (d : F.Data) (b : J.Data) :
    (∃ e : Node d ≃ Node b, ∀ i j, cartan b (e i) (e j) = cartan d i j) ∧
      (TypeAC d ↔ TypeAC b) ∧ (EtaleDerivedCover d ↔ EtaleDerivedCover b) := by
  let h := red.extendField (AlgebraicClosure K)
  obtain ⟨P⟩ := flag_existence (AlgebraicClosure K) _ h
  obtain ⟨a⟩ := P.data_exists h
  obtain ⟨⟨e,he⟩,et⟩ := from_closure red a d
  obtain ⟨⟨f,hf⟩,ft⟩ := from_closure red a b
  refine ⟨⟨e.symm.trans f,fun i j => ?_⟩,et.symm.trans ft,ground_independent red d b⟩
  exact (hf (e.symm i) (e.symm j)).trans
    (by simpa only [Equiv.apply_symm_apply] using (he (e.symm i) (e.symm j)).symm)

theorem absolute_type (red : G.Reductive) (d : J.Data) :
    TypeACOnly (G.extendField (AlgebraicClosure K)) ↔ TypeAC d := by
  let h := red.extendField (AlgebraicClosure K)
  obtain ⟨P⟩ := flag_existence (AlgebraicClosure K) _ h
  obtain ⟨a⟩ := P.data_exists h
  exact (type_only h a).trans (from_closure red a d).2


end
end PhaseTwo.DRefine
