import PhaseTwo.HeightKernelTransport
import CharTwo.TowerBar

/-! # Geometric Levi restriction over every field extension -/

namespace PhaseTwo.HeightKernel
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
set_option autoImplicit false
set_option maxHeartbeats 720000
variable {K A B C D : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]
    {L : AffineGroup K A} {G : AffineGroup K B}
    {X : G.AlgebraAction C} {Y : L.AlgebraAction D} {ι : L.Hom G}
    {F : L.Flag} {d : F.Data}
open CharTwo.AstraSprint.Levi
open scoped TensorProduct
variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {E : Type} [Field E] [Algebra K E] [CharP E 2]


open _root_.PhaseTwo.ABComplement

theorem levi_ascent [IsAlgClosed K] [IsAlgClosed E] (rL : L.Reductive) (rG : G.Reductive)
    (h : IsLevi ι) : IsLevi (ι.scalarExtension E) := by
  obtain ⟨ρ,hρ⟩ := (levi_iff_scheme rL rG).mp h
  exact SchemeComplement.levi (SchemeComplement.scalarExtension E hρ) (rL.extendField E)

theorem levi_geometric (rL : L.Reductive) (rG : G.Reductive)
    (h : IsLevi (ι.scalarExtension (AlgebraicClosure K)))
    (E : Type) [Field E] [Algebra K E] [IsAlgClosed E] : IsLevi (ι.scalarExtension E) := by
  let D := AlgebraicClosure K
  let i : D →ₐ[K] E := IsAlgClosed.lift
  let : Algebra D E := i.toRingHom.toAlgebra
  let : IsScalarTower K D E := IsScalarTower.of_algebraMap_eq fun k => (i.commutes k).symm
  let := charP_of_injective_algebraMap (algebraMap K E).injective 2
  have ht := levi_ascent (E := E) (rL.extendField D) (rG.extendField D) h
  exact levi_transport (rL.extendField E) ((rL.extendField D).extendField E)
    ((rG.extendField D).extendField E) (L.towerIso D E) (G.towerIso D E)
    (L.tower_natural D E ι).symm ht

theorem levi_tower (rL : L.Reductive) (rG : G.Reductive)
    (h : IsLevi (ι.scalarExtension (AlgebraicClosure K)))
    (E : Type) [Field E] [Algebra K E] :
    IsLevi ((ι.scalarExtension E).scalarExtension (AlgebraicClosure E)) := by
  let D := AlgebraicClosure E
  let := Algebra.compHom D (algebraMap K E)
  let := IsScalarTower.of_compHom K E D
  let := charP_of_injective_algebraMap (algebraMap K D).injective 2
  have he := levi_geometric rL rG h D
  apply levi_transport ((rL.extendField E).extendField D) (rL.extendField D) (rG.extendField D)
    (L.towerIso E D).reverse (G.towerIso E D).reverse _ he
  apply Hom.ext
  apply AlgHom.ext
  intro x
  change ((ι.scalarExtension E).scalarExtension D).pull ((G.towerIso E D).inv.pull x) =
    (L.towerIso E D).inv.pull ((ι.scalarExtension D).pull x)
  have hi (y : D ⊗[K] B) : (G.towerIso E D).hom.pull ((G.towerIso E D).inv.pull y) = y := by
    change ((G.towerIso E D).inv.comp (G.towerIso E D).hom).pull y = _
    rw [(G.towerIso E D).left]
    rfl
  have hu := congrArg (fun u => u.pull ((G.towerIso E D).inv.pull x)) (L.tower_natural E D ι)
  simp only [Hom.comp_pull,hi] at hu
  rw [← hu]
  change _ = ((L.towerIso E D).hom.comp (L.towerIso E D).inv).pull _
  rw [(L.towerIso E D).right]
  rfl


end
end PhaseTwo.HeightKernel
