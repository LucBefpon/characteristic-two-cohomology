import PhaseTwo.ManuscriptLateMixedAC
import PhaseTwo.ManuscriptLateClassicalG2Source
import PhaseTwo.ManuscriptLateSimpleCoordinates

/-! # Corollary 12.5, the G₂ factor through the SL₄ torsor -/
namespace PhaseTwo.ManuscriptLate.Mixed
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.AstraSprint.Lines
open PhaseTwo.DerivedCover PhaseTwo.Rep
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
variable {K A B R S C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {H : AffineGroup K B} {L : AffineGroup K C}
    {f : R →ₐ[K] A} {g : S →ₐ[K] B}

open CharTwo.G2SL4 CharTwo.DegreeTable CharTwo.PhaseTwo.AC
attribute [local instance] SL4.finite_type
variable {F : G.Flag} {d : F.Data} [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]

omit [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A] in
theorem weights {n : ℕ} {T : CartanSystem n} (ht : HasType d T)
    (sc : DegreeTable.SimplyConnected ht) : Function.Bijective (restriction d) := by
  constructor
  · intro x y h
    apply sc.weightEquiv.injective
    exact funext fun i => congrFun h (ht.simpleEquiv i)
  intro t
  obtain ⟨x,hx⟩ := sc.weightEquiv.surjective (t ∘ ht.simpleEquiv)
  refine ⟨x,?_⟩
  funext j
  obtain ⟨i,rfl⟩ := ht.simpleEquiv.surjective j
  exact congrFun hx i

theorem sl4 (K : Type) [Field K] [IsAlgClosed K] [CharP K 2] :
    Stable K (SL4.group K).Cone := by
  let red := SL4.reductive K
  let ht := SL4.stdData_hasType K
  obtain ⟨hs,hc⟩ := Perpendicular.simply red (weights ht (SL4.stdData_simplyConnected K))
  exact source_AC hs hc (Classical.of_A red ht)

theorem source_G2 (hs : Semisimple G) (ht : HasType d typeG2) : Stable K G.Cone := by
  let : Algebra.FiniteType K G.Cone := Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  let sc := Classical.g2_weights hs ht
  let M := AstraSprint.SL4.lieIsoPsl4_of_G2 hs.reductive ht sc
  have h := sl4_torsor_of_iso M hs.reductive ht sc
  let := M.pullCone.toRingHom.toAlgebra
  let : IsScalarTower K G.Cone (SL4.group K).Cone :=
    IsScalarTower.of_algebraMap_eq fun a => (M.pullCone.commutes a).symm
  obtain ⟨b,_⟩ := h.basis
  exact (sl4 K).down b 0

end
end PhaseTwo.ManuscriptLate.Mixed
