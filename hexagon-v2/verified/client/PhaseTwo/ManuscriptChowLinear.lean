import PhaseTwo.ManuscriptChowFreeness

/-!
# Extending linear coordinates across a single denominator
-/
namespace PhaseTwo.ManuscriptChow
noncomputable section
open CharTwo CharTwo.ExtensionA204.ChowObstruction
open _root_.PhaseTwo.Parity Module
open scoped Classical TensorProduct Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {F R A B : Type} [Field F] [CommRing R] [CommRing A] [CommRing B]

variable [Algebra R A] {E : Type} [Field E] [Algebra R E] {s : R}

theorem extend_linear (W : Submodule R A) (f : W →ₗ[R] E)
    (h : ∀ x, ∃ n : ℕ, s^n • x ∈ W) (hs : algebraMap R E s ≠ 0) :
    ∃ g : A →ₗ[R] E, ∀ x : W, g x = f x := by
  have hs' (n : ℕ) : algebraMap R E (s^n) ≠ 0 := by
    rw [map_pow]; exact pow_ne_zero n hs
  choose n hn using h
  let w (x : A) : W := ⟨_,hn x⟩
  let g (x : A) : E := (algebraMap R E (s^(n x)))⁻¹ * f (w x)
  have he (x : A) (m : ℕ) (hm : s^m • x ∈ W) :
      s^m • g x = f ⟨_,hm⟩ := by
    apply mul_left_cancel₀ (hs' (n x))
    rw [← Algebra.smul_def,← Algebra.smul_def,smul_comm,show s^(n x) • g x = f (w x) by
      rw [Algebra.smul_def]; exact mul_inv_cancel_left₀ (hs' _) _,← map_smul,← map_smul]
    apply congrArg f
    exact Subtype.ext (smul_comm _ _ x)
  have hadd (x y : A) : g (x+y) = g x + g y := by
    let m := n x + n y
    have hx : s^m • x ∈ W := by
      unfold m
      rw [pow_add,mul_smul,smul_comm]; exact W.smul_mem _ (hn x)
    have hy : s^m • y ∈ W := by
      unfold m
      rw [pow_add,mul_smul]; exact W.smul_mem _ (hn y)
    have hz : s^m • (x+y) ∈ W := by rw [smul_add]; exact W.add_mem hx hy
    apply mul_left_cancel₀ (hs' m)
    rw [← Algebra.smul_def,← Algebra.smul_def,smul_add,he _ _ hx,he _ _ hy,he _ _ hz,← map_add]
    exact congrArg f (Subtype.ext (smul_add _ _ _))
  have hmul (r : R) (x : A) : g (r • x) = r • g x := by
    have hx : s^(n x) • (r • x) ∈ W := by rw [smul_comm]; exact W.smul_mem _ (hn _)
    apply mul_left_cancel₀ (hs' (n x))
    rw [← Algebra.smul_def,← Algebra.smul_def,he _ _ hx,smul_comm _ _ (g x),he _ _ (hn _),← map_smul]
    exact congrArg f (Subtype.ext (smul_comm _ _ _))
  refine ⟨⟨⟨g,hadd⟩,hmul⟩,?_⟩
  intro x
  change g x.val = f x
  have hx : s^0 • x.val ∈ W := by rw [pow_zero,one_smul];exact x.property
  simpa only [pow_zero,one_smul] using he _ 0 hx

end
end PhaseTwo.ManuscriptChow
