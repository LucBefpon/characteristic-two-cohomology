import PhaseTwo.CoverAction

/-!
# Finitely many coefficients control a transformed presentation
-/
namespace PhaseTwo.CoverField
noncomputable section
open CharTwo CharTwo.AffineGroup CoverTwist DerivedCover
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A B : Type} [CommRing A] [Algebra K A] [CommRing B]

/-- A property holds for all automorphisms fixing a finite list of scalars. -/
def Near (P : (L ≃ₐ[K] L) → Prop) : Prop :=
  ∃ s : Set L, s.Finite ∧ ∀ σ : L ≃ₐ[K] L, (∀ c ∈ s, σ c = c) → P σ

namespace Near
variable {P Q : (L ≃ₐ[K] L) → Prop}

theorem mono (h : Near P) (f : ∀ σ, P σ → Q σ) : Near Q := by
  obtain ⟨s,hs,h⟩ := h
  exact ⟨s,hs,fun σ e => f σ (h σ e)⟩

theorem both (h : Near P) (g : Near Q) : Near fun σ => P σ ∧ Q σ := by
  obtain ⟨s,hs,h⟩ := h
  obtain ⟨t,ht,g⟩ := g
  exact ⟨s ∪ t,hs.union ht,fun σ e =>
    ⟨h σ (fun c hc => e c (Or.inl hc)),g σ (fun c hc => e c (Or.inr hc))⟩⟩

theorem many {ι : Type} [Finite ι] {P : ι → (L ≃ₐ[K] L) → Prop} (h : ∀ i, Near (P i)) :
    Near fun σ => ∀ i, P i σ := by
  unfold Near at h
  choose s hs hp using h
  exact ⟨⋃ i, s i,Set.finite_iUnion hs,fun σ he i =>
    hp i σ fun c hc => he c (Set.mem_iUnion.mpr ⟨i,hc⟩)⟩

theorem base (z : L ⊗[K] A) : Near fun σ : L ≃ₐ[K] L => coefficients σ A z = z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => exact (hx.both hy).mono fun σ h => by rw [map_add,h.1,h.2]
  | tmul l a => exact ⟨{l},Set.finite_singleton l,fun σ h => by
      simp only [coefficients_apply,h l (Set.mem_singleton l)]⟩

end Near

open MvPolynomial

variable {n : ℕ} [Algebra (L ⊗[K] A) B]

def reevaluate (σ : L ≃ₐ[K] L) (f : MvPolynomial (Fin n) (L ⊗[K] A) →ₐ[L ⊗[K] A] B) :
    MvPolynomial (Fin n) (L ⊗[K] A) →+* B :=
  eval₂Hom ((algebraMap (L ⊗[K] A) B).comp (coefficients σ A).toRingHom)
    (fun i => f (X i))

theorem reevaluate_C (σ : L ≃ₐ[K] L) (f : MvPolynomial (Fin n) (L ⊗[K] A) →ₐ[L ⊗[K] A] B)
    (z : L ⊗[K] A) : reevaluate σ f (C z) = algebraMap (L ⊗[K] A) B (coefficients σ A z) :=
  eval₂Hom_C _ _ _

theorem reevaluate_X (σ : L ≃ₐ[K] L) (f : MvPolynomial (Fin n) (L ⊗[K] A) →ₐ[L ⊗[K] A] B)
    (i : Fin n) : reevaluate σ f (X i) = f (X i) :=
  eval₂Hom_X' _ _ _

theorem near_eval (f : MvPolynomial (Fin n) (L ⊗[K] A) →ₐ[L ⊗[K] A] B)
    (p : MvPolynomial (Fin n) (L ⊗[K] A)) :
    Near fun σ : L ≃ₐ[K] L => reevaluate σ f p = f p := by
  induction p using MvPolynomial.induction_on with
  | C z => exact (Near.base z).mono fun σ h => by rw [reevaluate_C,h]; exact (f.commutes z).symm
  | add x y hx hy => exact (hx.both hy).mono fun σ h => by rw [map_add,map_add,h.1,h.2]
  | mul_X x i hx => exact hx.mono fun σ h => by rw [map_mul,map_mul,h,reevaluate_X]

theorem near_relations (f : MvPolynomial (Fin n) (L ⊗[K] A) →ₐ[L ⊗[K] A] B)
    (fg : (RingHom.ker f.toRingHom).FG) :
    Near fun σ : L ≃ₐ[K] L => RingHom.ker f.toRingHom ≤ RingHom.ker (reevaluate σ f) := by
  obtain ⟨s,hs,he⟩ := Submodule.fg_def.mp fg
  let := hs.to_subtype
  have h := Near.many (fun i : s => near_eval f i.val)
  apply h.mono
  intro σ hσ
  rw [← he]
  apply Ideal.span_le.mpr
  intro p hp
  rw [SetLike.mem_coe,RingHom.mem_ker,hσ ⟨p,hp⟩]
  exact RingHom.mem_ker.mp (he ▸ (show p ∈ Submodule.span _ s from Submodule.subset_span hp) :
    p ∈ RingHom.ker f.toRingHom)

end
end PhaseTwo.CoverField
