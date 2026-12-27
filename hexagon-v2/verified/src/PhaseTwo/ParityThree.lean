import PhaseTwo.ParityThreeChart

/-!
# The threefold of the parity obstruction is a normal domain

This also holds over imperfect fields. The only restrictions on the
parameters are their nonvanishing.
-/
namespace PhaseTwo.Parity
noncomputable section
open scoped TensorProduct
open CharTwo MvPolynomial CharTwo.Vertex.ScalarRestriction
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {F L : Type} [Field F] [Field L] [Algebra F L] [CharP F 2]

omit [CharP F 2] in
theorem chart_retraction {a b : F} {α β γ : L} {B : Type} [CommRing B] [Algebra F B]
    [CharP B 2] (hα : α ^ 2 = algebraMap F L a) (hβ : β ^ 2 = algebraMap F L b)
    (hγ : α * β * γ = 1) (f : Three a b →ₐ[F] MvPolynomial (Fin 3) L)
    (hf : ∀ z, f (universal a b z) = freeChart (C α) (C β) (C γ) X z)
    (i : Three a b →ₐ[F] B) (j : L →ₐ[F] B) :
    ∃ g : MvPolynomial (Fin 3) L →ₐ[F] B, g.comp f = i := by
  let s : Fin 4 → B := i ∘ universal a b
  have hs : threefold a b s = 0 := by
    unfold s
    rw [← threefold_map,universal_relation,map_zero]
  have hj (x : F) (δ : L) (h : δ ^ 2 = algebraMap F L x) :
      j δ ^ 2 = algebraMap F B x := by
    rw [← map_pow,h,j.commutes]
  let y := ![linearRoot (j α) (j β) s,s 1,s 2]
  let g : MvPolynomial (Fin 3) L →ₐ[F] B := {
    __ := eval₂Hom j.toRingHom y
    commutes' x := by
      change eval₂Hom j.toRingHom y _ = _
      rw [MvPolynomial.algebraMap_apply,eval₂Hom_C]
      exact j.commutes x }
  have gy : g ∘ X = y := funext (eval₂Hom_X' j.toRingHom y)
  have gc (x : L) : g (C x) = j x := eval₂Hom_C j.toRingHom y _
  have hinv : g.comp f = i := by
    apply Ideal.Quotient.algHom_ext F
    apply MvPolynomial.algHom_ext
    intro z
    change g (f (universal a b z)) = s z
    rw [hf,chart_map,gy,gc,gc,gc]
    exact congrFun (chart_inverse (γ := j γ) (by rw [← map_mul,← map_mul,hγ,map_one]) s
      ((root_relation (hj _ _ hα) (hj _ _ hβ) s).mp hs)) z
  exact ⟨g,hinv⟩

theorem three_of_roots {a b : F} {α β γ : L}
    (hα : α ^ 2 = algebraMap F L a) (hβ : β ^ 2 = algebraMap F L b) (hγ : α * β * γ = 1) :
    IsDomain (Three a b) ∧ IsIntegrallyClosed (Three a b) := by
  let : CharP L 2 := (Algebra.charP_iff F L 2).mp inferInstance
  let c : L →+* MvPolynomial (Fin 3) L := C
  have hc (x : F) (δ : L) (h : δ ^ 2 = algebraMap F L x) :
      c δ ^ 2 = algebraMap F (MvPolynomial (Fin 3) L) x := by
    rw [← map_pow,h,MvPolynomial.algebraMap_apply]
  have hr : threefold a b (freeChart (c α) (c β) (c γ) X) = 0 := by
    rw [root_relation (hc _ _ hα) (hc _ _ hβ),chart_root (by
      rw [← map_mul,← map_mul,hγ,map_one])]
    rfl
  obtain ⟨f,hf⟩ := chart_point _ hr
  let := f.toRingHom.domain_nontrivial
  let := Function.Injective.nontrivial (include_injective F L (Three a b))
  let B := Three a b ⊗[F] L
  let : CharP (Three a b ⊗[F] L) 2 :=
    (Algebra.charP_iff F (Three a b ⊗[F] L) 2).mp inferInstance
  let i : Three a b →ₐ[F] B := Algebra.TensorProduct.includeLeft
  let j : L →ₐ[F] B := Algebra.TensorProduct.includeRight
  obtain ⟨g,hg⟩ := chart_retraction (B := Three a b ⊗[F] L) hα hβ hγ f hf i j
  exact normal_of_chart (L := L) (R := Three a b) f g (fun x => DFunLike.congr_fun hg x)

theorem three_domain_normal {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsDomain (Three a b) ∧ IsIntegrallyClosed (Three a b) := by
  let e := algebraMap F (AlgebraicClosure F)
  obtain ⟨α,hα⟩ := IsAlgClosed.exists_pow_nat_eq (e a) (by decide : 0 < 2)
  obtain ⟨β,hβ⟩ := IsAlgClosed.exists_pow_nat_eq (e b) (by decide : 0 < 2)
  have h : α * β ≠ 0 := by
    intro hz
    have he : e (a * b) = 0 := by rw [map_mul,← hα,← hβ,← mul_pow,hz,zero_pow (by decide)]
    exact mul_ne_zero ha hb ((map_eq_zero_iff e e.injective).mp he)
  exact three_of_roots hα hβ (mul_inv_cancel₀ h)

theorem three_domain {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : IsDomain (Three a b) :=
  (three_domain_normal ha hb).1

theorem three_normal {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : IsIntegrallyClosed (Three a b) :=
  (three_domain_normal ha hb).2

end
end PhaseTwo.Parity
