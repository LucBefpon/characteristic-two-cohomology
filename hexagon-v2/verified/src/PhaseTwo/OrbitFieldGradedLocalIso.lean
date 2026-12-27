import PhaseTwo.OrbitFieldGradedLocalIntegration

/-! # The tangent map and every infinitesimal neighborhood under a marked isomorphism -/

namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.Symbol Multiplicity
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K L A B : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {m : Ideal A} {n : Ideal B}


variable {q : A →ₐ[K] K} {p : B →ₐ[K] K} {e : A ≃ₐ[K] B}
    (he : p.comp e.toAlgHom = q)

include he in
theorem graded_bijective : Function.Bijective (gradedArrow he) := by
  subst q
  have hj := JetAt.of_equiv e p
  exact ⟨hj.graded_injective,hj.graded_surjective⟩

def gradedIso : Tangent (RingHom.ker q) ≃ₐ[K] Tangent (RingHom.ker p) :=
  AlgEquiv.ofBijective _ (graded_bijective he)

theorem gradedIso_term (r : ℕ) (a : A) (ha : a ∈ (RingHom.ker q)^r) :
    gradedIso he (term (adic (RingHom.ker q)) r a ha) =
      term (adic (RingHom.ker p)) r (e a) (preserves_power he r ha) :=
  gradedArrow_term he ha

theorem gradedIso_preserves : Cone.Preserves (gradedIso he).toAlgHom := by
  intro r x hx
  obtain ⟨a,ha,rfl⟩ := mem_piece.mp hx
  exact mem_piece.mpr ⟨_,_,(gradedIso_term he r _ ha).symm⟩

theorem gradedIso_image (r : ℕ) :
    gradedIso he '' (piece K (RingHom.ker q) r : Set _) = (piece K (RingHom.ker p) r : Set _) := by
  ext x
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact gradedIso_preserves he ha
  exact (gradedIso_preserves he).onto (gradedIso he).surjective

def scaleIso (L : Type) [Field L] [Algebra K L] (e : A ≃ₐ[K] B) :
    L ⊗[K] A ≃ₐ[L] L ⊗[K] B :=
  Algebra.TensorProduct.congr (AlgEquiv.refl (R := L) (A₁ := L)) e

theorem scaleIso_tmul (e : A ≃ₐ[K] B) (c : L) (a : A) :
    scaleIso L e (c ⊗ₜ[K] a) = c ⊗ₜ[K] e a := rfl

theorem scaleIso_image (e : A ≃ₐ[K] B) (P : Submodule K A) :
    scaleIso L e '' (P.baseChange L : Set _) = ((P.map e.toLinearMap).baseChange L : Set _) := by
  have hs : (P.baseChange L).map (scaleIso L e).toLinearMap = (P.map e.toLinearMap).baseChange L := by
    rw [Submodule.baseChange_eq_span,Submodule.baseChange_eq_span,Submodule.map_span]
    simp only [Submodule.map_coe,Set.image_image]
    rfl
  rw [← hs,Submodule.map_coe]
  rfl

theorem scaleIso_graded (r : ℕ) :
    scaleIso L (gradedIso he) '' (part K L (RingHom.ker q) r : Set _) =
      (part K L (RingHom.ker p) r : Set _) := by
  have h : (piece K (RingHom.ker q) r).map (gradedIso he).toLinearMap =
      piece K (RingHom.ker p) r := by
    apply SetLike.coe_injective
    rw [Submodule.map_coe]
    exact gradedIso_image he r
  rw [part,scaleIso_image,h]

include he in
theorem jet_equiv (r : ℕ) :
    ∃ t : Jets q r ≃ₐ[K] Jets p r, ∀ a : A, t (jet q r a) = jet p r (e a) := by
  subst q
  exact (JetAt.of_equiv e p).jets r

end
end PhaseTwo.OrbitFieldGradedLocal
