import PhaseTwo.ManuscriptVolumeDilated
import Extension2C.PoincareOrbits
import CharTwo.VertexTracePairing

/-!
# The homogeneous polynomial coordinate pairing on the invariant subring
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

omit [Fintype σ] in
theorem monomial_degree (G : Regular.Grading (algebraMap K R) H)
    (hr : ∀ i, H m (r i)) (a : σ →₀ ℕ) :
    H (↑(m * Finsupp.degree a)) (aeval r (monomial a (1:K))) := by
  have h₁ : H 0 (1:R) := by simpa only [map_one] using G.scalar 1
  have h := word_grade (w := fun _ : Unit => 0) (g := fun _ => 1) G hr
    (fun _ => h₁) ((),a)
  have he := word_smul r (fun _ : Unit => 1) () a (1:K)
  rw [mul_one,one_smul] at he
  rw [he]
  simpa only [weight,add_zero] using h

omit [Fintype D] in
theorem dilated_coord (G : Regular.Grading (algebraMap K R) H)
    (ha : ∀ {q x}, H q x → ∀ c : Kˣ, α c x = (↑(c^q) : K) • x)
    (P : Presentation K (rescalePart H k) (k*m) (fun b => k*w b) r g)
    (Q : FreeBasis K H m w r g) (b : D) (c : Kˣ) (x : R) :
    aeval r (P.coord b (α c x)) = (↑(c^(w b:ℤ)) : K) • α c (aeval r (P.coord b x)) := by
  have hx : x ∈ Submodule.span K (Set.range (word r g)) := by rw [P.spanning];trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨j,a⟩,rfl⟩ := hx
    rw [ha (word_grade G Q.parameter Q.generator (j,a)),map_smul,map_smul,P.coord_word]
    by_cases he : b = j
    · subst j
      rw [ite_eq_left rfl,ha (monomial_degree G Q.parameter a),smul_smul,
        ← Units.val_mul,← zpow_add]
      congr 3
      simp only [weight,Nat.cast_add,add_comm]
    rw [ite_eq_right he,map_zero,map_zero,smul_zero,smul_zero]
  | zero => rw [map_zero,map_zero,map_zero,map_zero,smul_zero]
  | add x y _ _ hx hy =>
    simp only [map_add,hx,hy,smul_add]
  | smul j x _ hx =>
    simp only [map_smul,hx,smul_comm (↑(c^(w b:ℤ)) : K) j]

omit [Fintype D] in
theorem left_inverse (P : Presentation K H m w r g) (b : D) :
    Function.Injective (aeval (R := K) r) := by
  intro x y he
  have eq := congrArg (fun z => P.coord b (z * g b)) he
  simpa only [P.coord_eval,ite_true] using eq

end
end PhaseTwo.ManuscriptVolume
