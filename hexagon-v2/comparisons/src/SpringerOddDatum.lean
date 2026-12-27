import SpringerOddInterpolation
import SpringerCocycleSplit
import PhaseTwo.CoverFullDescent

/-!
# The full tensor-product descent datum for an odd-characteristic cover

The nilradical of the double tensor product need not be nilpotent.
Approximation first reduces the lift to a genuinely nilpotent ideal.
The two ways around the triple product agree by perfectness.
-/
noncomputable section
namespace SpringerOddDatum
open CharTwo CharTwo.AffineGroup
open _root_.PhaseTwo _root_.PhaseTwo.CoverTwist _root_.PhaseTwo.CoverField
open _root_.PhaseTwo.RegularLift _root_.PhaseTwo.DerivedCover
open _root_.PhaseTwo.ManuscriptPicard.Unipotent _root_.PhaseTwo.ManuscriptDetect
open Algebra.TensorProduct
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 970000
set_option synthInstance.maxHeartbeats 150000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A B : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra L B]
    [Algebra K B] [IsScalarTower K L B] {H : AffineGroup K A} {Y : AffineGroup L B}
    {π : Y.Hom (H.extendField L)} {p : ℕ}

theorem datum [Normal K L] [IsAlgClosed L] [Algebra.FiniteType K A] [Algebra.FiniteType L B]
    [Fact p.Prime] [CharP L p] (ho : p ≠ 2) (rad : Radical p (H.extendField L))
    (hπ : SchemeCover π) (hp : _root_.commutator (Y.Point L) = ⊤) :
    ∃ d : Datum π, ∀ x y : Y.Point L, d.transfer (x*y) = d.transfer x * d.transfer y := by
  let hy : SmoothConnected Y := ⟨hπ.reductive.smooth,hπ.reductive.connected⟩
  let := hy.domain p
  obtain ⟨_,_,g⟩ := ManuscriptOpposition.geometry hy
    (SpringerCoverComparison.radical_up rad hπ.isogeny)
  let t := fun σ => Classical.choice (SpringerOddUnique.lifts ho rad hπ σ)
  obtain ⟨f,hf,he,hr⟩ := SpringerOddInterpolation.family hπ.isogeny t
  obtain ⟨J,hJI,hJ,v,hv,hvπ,hvf⟩ := approximate hy.smooth π (rightScalar K L)
    (nilradical (L ⊗[K] L)) (fun _ h => mem_nilradical.mp h) (baseFamily π)
    (baseFamily_regular π) f hf he
  have hn : IsNilpotent (RingHom.ker (Ideal.Quotient.mkₐ L J)) := by
    rw [show RingHom.ker (Ideal.Quotient.mkₐ L J) = J from Ideal.Quotient.mkₐ_ker L J]
    exact hJ
  obtain ⟨z,hz,hzπ,hzv⟩ := (SpringerCocycle.splits g).lift_nilpotent hp hy.smooth hπ.isogeny
    (rightScalar K L) (Ideal.Quotient.mkₐ_surjective L J) hn
    (baseFamily π) (baseFamily_regular π) v hv hvπ
  refine datum_of_family Y.separating_of_reduced t z hz hzπ ?_
  intro σ x
  have e : Point.extend (reduceDouble K L) (z x) = f x :=
    (congrArg (Point.extend (Ideal.Quotient.factorₐ L hJI)) (hzv x)).trans (hvf x)
  rw [e,hr]

variable (d : Datum π) (sep : Y.separating)
    (hm : ∀ x y : Y.Point L, d.transfer (x*y) = d.transfer x * d.transfer y)
    {D : Type} [CommRing D] [Algebra K D] [Algebra L D] [IsScalarTower K L D]

include sep hm

theorem transfer_mul (x y : Y.Point D) :
    d.transfer (x*y) = d.transfer x * d.transfer y := by
  let u : Y.Point (B ⊗[L] B) := ⟨includeLeft⟩
  let v : Y.Point (B ⊗[L] B) := ⟨includeRight⟩
  let p := productMap x.eval y.eval
  have hx : Point.extend p u = x := Point.ext (AlgHom.ext (product_left x.eval y.eval))
  have hy : Point.extend p v = y := Point.ext (AlgHom.ext (product_right x.eval y.eval))
  have h := d.transfer_mul_of_sep hm (separated_square sep) u v
  have he := congrArg (Point.extend (tensorMap L (p.restrictScalars K))) h
  rwa [Datum.transfer_map,map_mul,map_mul,Datum.transfer_map,Datum.transfer_map,hx,hy] at he

def hom (d : Datum π) (sep : Y.separating)
    (hm : ∀ x y : Y.Point L, d.transfer (x*y) = d.transfer x * d.transfer y) :
    Y.Point D →* Y.Point (L ⊗[K] D) where
  toFun := d.transfer
  map_mul' := transfer_mul d sep hm
  map_one' := by
    have h := transfer_mul d sep hm (1 : Y.Point D) 1
    rw [one_mul] at h
    exact mul_left_cancel (h.symm.trans (mul_one _).symm)

theorem cocycle (hπ : CentralIsogeny π) (hp : _root_.commutator (Y.Point L) = ⊤) (b : B) :
    tensorMap L (d.δ.restrictScalars K) (d.δ b) =
      tensorMap L (includeRight : B →ₐ[K] L ⊗[K] B) (d.δ b) := by
  let f := hom d sep hm (D := L)
  let g := hom d sep hm (D := L ⊗[K] L)
  let t := tensorMap L (includeRight : L →ₐ[K] L ⊗[K] L)
  have he : g.comp f = (Point.extend t).comp f :=
    CoverCommutator.unique hπ hp d.perfect_over
  apply tensor_detect (fun x : Y.Point L => (tensorMap L (x.eval.restrictScalars K)).restrictScalars K)
  · intro a c h
    apply tensor_detect (fun x : Y.Point L => x.eval.restrictScalars K) _ h
    exact fun _ _ ht => sep ht
  intro x
  rw [d.perfect_left,d.perfect_right]
  exact congrArg (fun z : Y.Point (L ⊗[K] (L ⊗[K] L)) => z.eval b) (DFunLike.congr_fun he x)

#print axioms datum
#print axioms transfer_mul
#print axioms cocycle
end SpringerOddDatum
