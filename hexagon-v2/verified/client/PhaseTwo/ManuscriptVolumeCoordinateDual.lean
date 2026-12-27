import PhaseTwo.ManuscriptVolumeCoordinate

/-!
# Graded duality over the chosen parameter ring
-/
namespace PhaseTwo.ManuscriptVolume
noncomputable section
open CharTwo CharTwo.Jacobson Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 180000

variable {ι K E : Type} [Field K] [Field E] [Algebra K E]
    {s t : ι → E} {d e : ι → E →ₗ[K] E}

open CharTwo.Vertex CharTwo.Vertex.Injective CharTwo.Vertex.Free
open CharTwo.ExtensionA204.FaceAndDoubleRees CharTwo.Extension2C.PoincareAlgebra
open MvPolynomial
variable {σ D R : Type} [CommRing R] [Algebra K R] [Fintype σ] [Fintype D]
    {H : ℤ → R → Prop} {m k : ℕ} {w : D → ℕ} {r : σ → R} {g : D → R}
    {α : Kˣ → R ≃ₐ[K] R}

/-- The precomposition action makes the full polynomial dual a free module,
with generator lowering ordinary polynomial degree by N. -/
def Generator (α : Kˣ → R ≃ₐ[K] R) (r : σ → R) (N : ℤ) : Prop :=
  let _ := (aeval (R := K) r).toRingHom.toAlgebra
  ∃ f : R →ₗ[MvPolynomial σ K] MvPolynomial σ K, Perfect f ∧ Dilated α N f

theorem parameter_dual [IsDomain R] (G : Regular.Grading (algebraMap K R) H)
    (ha : ∀ {q x}, H q x → ∀ c : Kˣ, α c x = (↑(c^q) : K) • x)
    (hk : 0 < k) (hm : 0 < m)
    (P : Presentation K (rescalePart H k) (k*m) (fun b => k*w b) r g)
    {N : ℕ} {τ : D ≃ D} (ht : ∀ j, w j + w (τ j) = N) :
    System K H m r ∧ Generator α r N := by
  have hk0 : (k : ℤ) ≠ 0 := by omega
  have Q : FreeBasis K H m w r g := by
    refine ⟨hm,?_,?_,P.independent,P.spanning⟩
    · intro i
      have h := P.parameter i
      unfold rescalePart at h
      rw [Nat.cast_mul,ite_eq_left (dvd_mul_right _ _),Int.mul_ediv_cancel_left _ hk0] at h
      exact h
    intro b
    have h := P.generator b
    unfold rescalePart at h
    rw [Nat.cast_mul,ite_eq_left (dvd_mul_right _ _),Int.mul_ediv_cancel_left _ hk0] at h
    exact h
  obtain ⟨b,hb⟩ := Q.zero_shift G
  have htop : w (τ b) = N := by simpa only [hb,zero_add] using ht b
  have hh : ∀ j, k*w j + k*w (τ j) = k*w (τ b) := fun j => by rw [← mul_add,ht,htop]
  refine ⟨⟨hm,Q.parameter,left_inverse P b,P.finite⟩,?_⟩
  let := (aeval (R := K) r).toRingHom.toAlgebra
  have hr (p : Poly σ K) : algebraMap (Poly σ K) R p = aeval r p := rfl
  refine ⟨P.linearCoord hr (τ b),perfect_iff.mpr (P.adjoint_bijective hr
    (rescaleGrading G k hk) hh),?_⟩
  rw [← htop]
  exact dilated_coord G ha P Q (τ b)

end
end PhaseTwo.ManuscriptVolume
