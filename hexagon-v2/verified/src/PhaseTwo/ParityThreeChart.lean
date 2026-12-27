import PhaseTwo.ParityThreeDescent

/-!
# A polynomial chart after adjoining square roots

Write Y for the linear form whose square is the quadratic part.
The equation of the threefold then gives s₀ = Y². Solving for s₃
leaves the free coordinates (Y,s₁,s₂).
-/
namespace PhaseTwo.Parity
noncomputable section
open scoped TensorProduct
open CharTwo MvPolynomial CharTwo.ExtensionA204.ChowObstruction
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {F L R A : Type} [Field F] [Field L] [Algebra F L]
    [CommRing R] [Algebra F R] [CommRing A] [Algebra F A]

def linearRoot (α β : R) (s : Fin 4 → R) :=
  s 0 + α * s 1 + β * s 2 + α * β * s 3

def freeChart (α β γ : R) (x : Fin 3 → R) : Fin 4 → R :=
  ![x 0 ^ 2, x 1, x 2, γ * (x 0 + (x 0 ^ 2 + α * x 1 + β * x 2))]

theorem chart_root [CharP R 2] {α β γ : R} (h : α * β * γ = 1)
    (x : Fin 3 → R) : linearRoot α β (freeChart α β γ x) = x 0 := by
  change x 0 ^ 2 + α * x 1 + β * x 2 +
    α * β * (γ * (x 0 + (x 0 ^ 2 + α * x 1 + β * x 2))) = _
  rw [← mul_assoc,h,one_mul,add_comm (x 0),← add_assoc,CharTwo.add_self_eq_zero,zero_add]

theorem root_relation [CharP R 2] {a b : F} {α β : R}
    (hα : α ^ 2 = algebraMap F R a) (hβ : β ^ 2 = algebraMap F R b)
    (s : Fin 4 → R) : threefold a b s = 0 ↔ linearRoot α β s ^ 2 = s 0 := by
  simp only [threefold,linearRoot,CharTwo.add_sq,mul_pow,hα,hβ,map_mul,CharTwo.add_eq_zero]

theorem chart_inverse [CharP R 2] {α β γ : R} (h : α * β * γ = 1)
    (s : Fin 4 → R) (hs : linearRoot α β s ^ 2 = s 0) :
    freeChart α β γ ![linearRoot α β s,s 1,s 2] = s := by
  funext i
  fin_cases i
  · exact hs
  · rfl
  · rfl
  change γ * (linearRoot α β s + (linearRoot α β s ^ 2 + α * s 1 + β * s 2)) = s 3
  rw [hs,linearRoot,add_comm _ (α * β * s 3),add_assoc,CharTwo.add_self_eq_zero,add_zero,
    ← mul_assoc,mul_comm γ,h,one_mul]

theorem chart_map (g : R →ₐ[F] A) (α β γ : R) (x : Fin 3 → R) (i : Fin 4) :
    g (freeChart α β γ x i) = freeChart (g α) (g β) (g γ) (g ∘ x) i := by
  fin_cases i <;> simp [freeChart]

theorem chart_point {a b : F} (s : Fin 4 → R) (hs : threefold a b s = 0) :
    ∃ f : Three a b →ₐ[F] R, ∀ i, f (universal a b i) = s i := by
  let g := aeval (R := F) s
  have hz : g (chowPoly a b 1 0 0 0) = 0 := by
    rw [threefold_polynomial,threefold_map]
    have he : g ∘ X = s := funext (aeval_X _)
    rw [he,hs]
  have hker : Ideal.span {chowPoly a b 1 0 0 0} ≤ RingHom.ker g :=
    (Ideal.span_singleton_le_iff_mem _).mpr hz
  exact ⟨Ideal.Quotient.liftₐ _ g (fun _ hx => hker hx),fun i => aeval_X _ i⟩

end
end PhaseTwo.Parity
