import CharTwo.VertexOrbitOpenTriangle

/-!
# The comparison on actual affine charts

For every basic chart downstairs, the pullback is affine with coordinate
ring D[1/σ(s)], and the morphism acts by precomposition with the localized
ring homomorphism. The criterion on opens is stated on arbitrary tests.
-/
namespace CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
variable {K A B S T : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]

variable {D : Type} [CommRing D] [Algebra K D]
    {i : B →ₐ[K] A} {j : D →ₐ[K] A} {σ : B →ₐ[K] D}

def awayAlg (σ : B →ₐ[K] D) (s : B) :
    Localization.Away s →ₐ[K] Localization.Away (σ s) :=
  { away σ s with
    commutes' := fun k => by
      rw [IsScalarTower.algebraMap_apply K B (Localization.Away s)]
      exact (away_apply σ s _).trans (by
        rw [σ.commutes,IsScalarTower.algebraMap_apply K D (Localization.Away (σ s))]) }

theorem awayAlg_ring (σ : B →ₐ[K] D) (s : B) : (awayAlg σ s).toRingHom = away σ s := rfl

variable [Algebra.FiniteType K A] [IsDomain A] [Algebra.FiniteType K B] [Algebra.FiniteType K D]
    (e : j.comp σ = i) (sq : Local.Squares σ.toRingHom)
    (hi : Function.Injective i) (h : Covers i (charts i))
    (hj : Function.Injective j) (k : Covers j (charts j))
    {s : B} (hs : s ∈ charts i)

include e sq hi h hj k in
theorem covers_image (p : D →ₐ[K] S) :
    Covers p (σ '' charts i) ↔ Covers p (charts j) := by
  rw [←covers_triangle e sq hi h hj k p]
  unfold Covers
  rw [Set.image_image]
  rfl

def overChart (S : Type) [CommRing S] [Algebra K S] :
    (Localization.Away (σ s) →ₐ[K] S) ≃
      {p : Test K (charts j) S // IsUnit (p.val (σ s))} :=
  (principal K (U := σ '' charts i) (s := σ s) ⟨s,hs,rfl⟩ S).trans
    ((Equiv.subtypeEquivRight (fun p => covers_image e sq hi h hj k p)).subtypeEquiv
      (fun _ => Iff.rfl))

theorem overChart_natural (p : Localization.Away (σ s) →ₐ[K] S) (v : S →ₐ[K] T) :
    (overChart e sq hi h hj k hs T (v.comp p)).val =
      push v (overChart e sq hi h hj k hs S p).val := rfl

theorem chart_square (p : Localization.Away (σ s) →ₐ[K] S) :
    (comparison e h hj k).app (overChart e sq hi h hj k hs S p).val =
      (principal K hs S (p.comp (awayAlg σ s))).val :=
  Subtype.ext (AlgHom.ext fun b => congrArg p (away_apply σ s b).symm)

end
end CharTwo.OrbitOpen
