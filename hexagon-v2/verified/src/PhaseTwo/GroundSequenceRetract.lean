import PhaseTwo.GroundFiltrationBlock

/-! # Rational retractions from a family of separating matrix coefficients -/

namespace PhaseTwo.GroundSequence
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
variable {K A M L N : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {G : AffineGroup K A} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] [AddCommGroup N] [Module L N]
    {V : G.frobeniusTwist.Representation M} {Z : (G.extendField L).Representation N}
    {F : (G.extendField L).Flag} {d : F.Data}
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
open GroundFiltration UpperField HeightKernel Module
variable {D E : Type} [AddCommGroup D] [Module K D] [AddCommGroup E] [Module L E]
    {W : G.frobeniusTwist.Representation D} {Y : (G.extendField L).Representation E}
    {j : M →ₗ[K] D} {m : ℤ}


omit [CharP L 2] in
theorem retraction {m : ℤ} {c : F.P → ℕ} [Module.Finite K M]
    (s : Split d V m c) (hj : V.TestMap W j) (f : D →ₗ[K] Block d s.support c)
    (hi : Function.Injective (f.comp j))
    (he : ∀ k : Index s.support c, W.TestMap G.frobeniusTwist.leftRegular.rep
      ((GroundFiltration.component d k).comp f)) :
    ∃ a : D →ₗ[K] M, W.TestMap V a ∧ a.comp j = LinearMap.id := by
  let := (block_size d s.support c s.finite).1
  have ho := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank s.e.finrank_eq).mp hi
  let e : M ≃ₗ[K] Block d s.support c := LinearEquiv.ofBijective (f.comp j) ⟨hi,ho⟩
  let a := e.symm.toLinearMap.comp f
  have ha (x : D) : f (j (a x)) = f x := e.apply_symm_apply _
  refine ⟨a,?_,LinearMap.ext fun x => e.symm_apply_apply x⟩
  apply (Representation.intertwines_test _ _ _).mp
  apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
  intro u x
  have h := (Bar.FiniteGroup.intertwines_all _ _ _).mp
    ((Representation.intertwines_test _ _ _).mpr hj) u (a x)
  apply hi
  change f (j (V.action u (a x))) = f (j (a (W.action u x)))
  rw [← h,ha]
  funext k
  apply Subtype.ext
  have hb (y : D) : G.frobeniusTwist.leftRegular.rep.action u (f y k).val =
      (f (W.action u y) k).val :=
    (Bar.FiniteGroup.intertwines_all _ _ _).mp
      ((Representation.intertwines_test _ _ _).mpr (he k)) u y
  rw [← hb,← hb,ha]
end
end PhaseTwo.GroundSequence
