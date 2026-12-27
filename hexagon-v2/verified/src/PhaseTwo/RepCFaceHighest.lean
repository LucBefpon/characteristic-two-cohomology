import PhaseTwo.RepCFaceUpper

/-!
# Restriction on scheme upper invariants

The monoid algebra comparison intertwines the quotient with deletion of all
coefficients off the face. The weight test is the Laurent character equality
on all test rings.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Vertex
open CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan CharTwo.Extension.OrbitGeometry
open _root_.PhaseTwo.Orbit
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {J : Finset F.P} {X : G.AlgebraAction B} {Y : G.AlgebraAction C}
    {f : B →ₐ[K] C}

open CharTwo.Extension

structure SchemeUpperProjection (red : G.Reductive) (J : Finset F.P)
    (u : d.UpperIso X) (Y : G.AlgebraAction C) (f : B →ₐ[K] C) where
  equiv : d.upperInvariants Y ≃ₐ[K] AddMonoidAlgebra K (FaceData.face d J)
  weight : ∀ (a : F.P) (x : d.upperInvariants Y),
    (∀ (S : Type) [CommRing S] [Algebra K S] (t : Fin F.rank → Sˣ),
      Y.rep.onTest S ((Hull.incl F.T.τ.range).point ((F.T.chartEquiv S).symm t))
        (1 ⊗ₜ[K] x.val) = ((∏ i, t i ^ a i : Sˣ) : S) ⊗ₜ[K] x.val) ↔
      ∀ i : FaceData.face d J, i.val ≠ a → (equiv x).coeff i = 0
  onto : ∀ y : d.upperInvariants Y, ∃ x : d.upperInvariants X, f x.val = y.val
  restrict : ∀ (x : d.upperInvariants X) (y : d.upperInvariants Y), f x.val = y.val →
    ∀ i : FaceData.face d J, (equiv y).coeff i = ((u.scheme red).equiv x).coeff (faceToΛ d J i)

theorem scheme_upper_projection [IsReduced C] (red : G.Reductive)
    (u : d.UpperIso X) (he : PointEquivariant X Y f)
    (hf : ∀ i : d.Λ, i ∈ survivingWeights u f ↔ i.val ∈ FaceData.face d J)
    (h : HaboushPowerLift d X Y f) :
    Nonempty (SchemeUpperProjection red J u Y f) := by
  let sx := Subalgebra.equivOfEq _ _ (d.upperFixed_eq red X).symm
  let sy := Subalgebra.equivOfEq _ _ (d.upperFixed_eq red Y).symm
  let e := AlgEquiv.ofBijective (upperMap u J he) ⟨upperMap_inj u he hf,upperMap_surj u he hf h⟩
  refine ⟨⟨sy.trans e.symm,?_,?_,?_⟩⟩
  · intro a x
    refine (d.weight_laurent Y.rep a x.val).symm.trans ?_
    have hw := upperMap_weight u he hf (e.symm (sy x)) a
    change (e (e.symm (sy x))).val ∈ d.weight Y.rep a ↔ _ at hw
    rw [AlgEquiv.apply_symm_apply] at hw
    exact hw
  · intro y
    obtain ⟨p,hp⟩ := e.surjective (sy y)
    refine ⟨sx.symm (u.equiv.symm (AddMonoidAlgebra.mapDomainAlgHom K K
      (faceToΛ d J) p)),?_⟩
    exact congrArg Subtype.val hp
  intro x y hxy i
  apply highest_restriction u he hf (w := sx x) (p := e.symm (sy y))
  exact (congrArg Subtype.val (e.apply_symm_apply (sy y))).trans hxy.symm


end PhaseTwo.Rep
