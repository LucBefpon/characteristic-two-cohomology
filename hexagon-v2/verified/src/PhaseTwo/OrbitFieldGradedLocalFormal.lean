import PhaseTwo.OrbitFieldGradedLocalCompletion
import PhaseTwo.OrbitFieldGradedLocalRegularMarks
import PhaseTwo.OrbitFieldGradedLocalRootRange

/-! # Formal comparison over the ground field at regular marks or on integrating pairs -/
namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.Symbol Multiplicity
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K L A B : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {m : Ideal A} {n : Ideal B}

variable {q : A →ₐ[K] K} {p : B →ₐ[K] K}
    {s : Tangent (RingHom.ker q) ≃ₐ[K] Tangent (RingHom.ker p)}


theorem realized_of_equiv [Algebra.FiniteType K B] {e : A ≃ₐ[K] B}
    (he : p.comp e.toAlgHom = q) : Realized (gradedIso he) := by
  let r := AlgEquiv.refl (R := K) (A₁ := B)
  refine ⟨B,_,_,inferInstance,p,e.toAlgHom,r.toAlgHom,he,rfl,
    JetAt.of_equiv e p,JetAt.of_equiv r p,?_⟩
  have hr : gradedArrow (f := r.toAlgHom) (y := p) rfl = AlgHom.id K _ := by
    apply ext_linear
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_piece.mp hx
    rw [gradedArrow_term]
    rfl
  intro x
  exact (DFunLike.congr_fun hr (gradedIso he x)).symm

/-- One common étale chart and a compatible identification of the entire
system of formal neighborhoods with the prescribed associated graded. -/
def Formal (s : Tangent (RingHom.ker q) ≃ₐ[K] Tangent (RingHom.ker p)) : Prop :=
  Cone.Preserves s.toAlgHom ∧ Realized s ∧
    ∃ (e : ∀ n, Jets q n ≃ₐ[K] Jets p n) (w : completion q ≃ₐ[K] completion p),
      Coordinated s e ∧
      ∀ n (z : completion q), projectJet p n (w z) = e n (projectJet q n z) ∧
        (w z ∈ RingHom.ker (projectJet p n) ↔ z ∈ RingHom.ker (projectJet q n))

theorem Realized.formal (h : Realized s) (hs : Cone.Preserves s.toAlgHom) :
    Formal s := by
  obtain ⟨e,he⟩ := h.jets
  exact ⟨hs,h,e,he.complete,he,fun n z => ⟨he.project n z,he.filtered n z⟩⟩

theorem regular_formal [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (hq : Regular q) (hp : Regular p) (hs : Cone.Preserves s.toAlgHom) : Formal s :=
  (regular_realized hq hp hs).formal hs

theorem formal_equiv [Algebra.FiniteType K B] {e : A ≃ₐ[K] B}
    (he : p.comp e.toAlgHom = q) : Formal (gradedIso he) :=
  (realized_of_equiv he).formal (gradedIso_preserves he)

end
end PhaseTwo.OrbitFieldGradedLocal
