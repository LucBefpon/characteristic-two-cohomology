import PhaseTwo.IntegrationCover
import PhaseTwo.OrbitFieldMarkedPair
import PhaseTwo.OrbitFieldSplitReduced

/-!
# Embedding the parameter ring in the functions on a split form

The use of a separable field here is essential to the reducedness argument.
The dense paired representative comes with an actual line over that field.
-/
namespace PhaseTwo.IntegrationCover
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open SquarePair
variable {K R S T : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    [CommRing T] [Algebra K T]
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A} [CharP K 2] [Algebra.FiniteType K A]
attribute [local instance] LineRing.polynomial_reduced
variable (red : G.Reductive)
open KernelField CharTwo.AffineGroup.AlgebraAction
variable {E : Type} [Field E] [Algebra K E] [CharP E 2]

theorem embeds (x : Null (G.extendField E)) (hd : Dense (red.extendField E) x)
    {φ : (additiveLine E).Hom (G.extendField E)}
    (hφ : LineField.Canonical (red.extendField E) x φ) :
    ∃ w : Coord red →ₐ[K] E ⊗[K] A, Function.Injective w ∧
      ∀ a, w (projection red a) =
        ((G.extendField E).coneAction (red.extendField E).smooth).orbitAt
          (LineField.atNull x) (G.scalarCone E red.smooth a) := by
  obtain ⟨hc,hi⟩ := Geometric.reductions (R := E) red
  let := (red.extendField E).domain
  let j := G.scalarCone_extends E red.smooth
  let y := ((G.extendField E).coneAction (red.extendField E).smooth).orbitAt (LineField.atNull x)
  obtain ⟨q,hq⟩ := LineRing.paired_orbit _ x hφ
  have hp := (LineRing.pair_base red y q).mpr hq
  obtain ⟨w,hw,_⟩ := lifts red hp
  have hinj : Function.Injective (j.point y) := hd.comp j.injective
  exact ⟨w,LineRing.minimal red (AlgHom.id K _) hinj hw,fun a => DFunLike.congr_fun hw a⟩

theorem splitting_embedding :
    ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧ IsGalois K E ∧
      ∃ w : Coord red →ₐ[K] E ⊗[K] A, Function.Injective w := by
  obtain ⟨E,hf,hg,_,_,_,_,r,_,i,hd,_,_,hφ,_⟩ := OrbitFieldMarkedPair.finite_tests red
  obtain ⟨w,hw,_⟩ := embeds red (r.point i) hd hφ
  exact ⟨E,hf,hg,w,hw⟩

omit [CharP E 2] in
theorem reduced_of_embedding [Algebra.IsSeparable K E]
    (w : Coord red →ₐ[K] E ⊗[K] A) (hw : Function.Injective w)
    (S : Type) [CommRing S] [Algebra K S] [IsReduced S] :
    IsReduced (Coord red ⊗[K] S) := by
  let := AffineGroup.Smooth.tensor_reduced (G := G) red.smooth S
  let := (OrbitFieldSplit.square_independent K E).tensor (A ⊗[K] S)
  let : IsReduced ((E ⊗[K] A) ⊗[K] S) :=
    isReduced_of_injective _ (Algebra.TensorProduct.assoc K K K E A S).injective
  exact isReduced_of_injective (tensorMap S w) (tensorMap_inj S w hw)

theorem reduced_tensor (S : Type) [CommRing S] [Algebra K S] [IsReduced S] :
    IsReduced (Coord red ⊗[K] S) := by
  obtain ⟨E,hf,hg,w,hw⟩ := splitting_embedding red
  exact reduced_of_embedding red (E := E) w hw S

theorem tensor_reduced (S : Type) [CommRing S] [Algebra K S] [IsReduced S] :
    IsReduced (S ⊗[K] Coord red) := by
  let := reduced_tensor red S
  exact isReduced_of_injective _ (Algebra.TensorProduct.comm K S (Coord red)).injective

end
end PhaseTwo.IntegrationCover
