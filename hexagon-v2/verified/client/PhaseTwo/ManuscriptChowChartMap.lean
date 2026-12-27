import PhaseTwo.ManuscriptChowOrigin

/-!
# An actual isomorphism with affine three-space over a splitting field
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

open MvPolynomial Algebra.TensorProduct
variable {a b : F} [CharP F 2] {E : Type} [Field E] [Algebra F E]

omit [CharP F 2] in
theorem chart_recover [Algebra F A] [CharP A 2] {α β γ : E}
    (hα : α^2 = algebraMap F E a) (hβ : β^2 = algebraMap F E b) (hγ : α*β*γ = 1)
    (i : Three a b →ₐ[F] A) (j : E →ₐ[F] A) (s : Fin 4 → A) (hs : s = i ∘ universal a b) :
    freeChart (j α) (j β) (j γ) ![linearRoot (j α) (j β) s,s 1,s 2] = s := by
  apply chart_inverse (by rw [← map_mul,← map_mul,hγ,map_one])
  apply (root_relation (a := a) (b := b) (by rw [← map_pow,hα,j.commutes])
    (by rw [← map_pow,hβ,j.commutes]) s).mp
  rw [hs,← threefold_map,universal_relation,map_zero]

omit [CharP F 2] in
theorem chart_lift [Algebra F A] [Algebra E A] [IsScalarTower F E A] [CharP A 2]
    {α β γ : E}
    (hα : α^2 = algebraMap F E a) (hβ : β^2 = algebraMap F E b) (hγ : α*β*γ = 1)
    (i : Three a b →ₐ[F] A) (f : Three a b →ₐ[F] MvPolynomial (Fin 3) E)
    (hf : ∀ z, f (universal a b z) = freeChart (C α) (C β) (C γ) X z) :
    ∃ ψ : MvPolynomial (Fin 3) E →ₐ[E] A, ∀ x, ψ (f x) = i x := by
  let j := IsScalarTower.toAlgHom F E A
  let s := i ∘ universal a b
  let y : Fin 3 → A := ![linearRoot (j α) (j β) s,s 1,s 2]
  let ψ : MvPolynomial (Fin 3) E →ₐ[E] A := aeval y
  have hψ (z) : ψ (C z) = j z := aeval_C y z
  have h : (ψ.restrictScalars F).comp f = i := by
    apply Ideal.Quotient.algHom_ext F
    apply MvPolynomial.algHom_ext
    intro z
    change ψ (f (universal a b z)) = s z
    rw [hf,chart_map ψ,hψ,hψ,hψ,show ψ ∘ X = y from funext (aeval_X y)]
    exact congrFun (chart_recover hα hβ hγ i j s rfl) z
  exact ⟨ψ,fun x => DFunLike.congr_fun h x⟩

omit [CharP F 2] [Algebra F E] in
theorem chart_onto [Algebra E A] [CharP E 2] {α β γ : E} (hγ : α*β*γ = 1)
    (φ : A →ₐ[E] MvPolynomial (Fin 3) E) (s : Fin 4 → A)
    (hs : ∀ z, φ (s z) = freeChart (C α) (C β) (C γ) X z) :
    Function.Surjective φ := by
  have hh (i : Fin 3) : X i ∈ φ.range := by
    fin_cases i
    · refine ⟨linearRoot (algebraMap E A α) (algebraMap E A β) s,?_⟩
      change φ (linearRoot (algebraMap E A α) (algebraMap E A β) s) = X 0
      have hφ (c : E) : φ (algebraMap E A c) = C c := φ.commutes c
      rw [linearRoot,map_add,map_add,map_add,map_mul,map_mul,map_mul,map_mul,hφ,hφ,hs,hs,hs,hs]
      exact chart_root (show (C α : MvPolynomial (Fin 3) E) * C β * C γ = 1 by
        rw [← map_mul,← map_mul,hγ,map_one]) X
    · exact ⟨s 1,hs 1⟩
    exact ⟨s 2,hs 2⟩
  intro y
  change y ∈ φ.range
  induction y using MvPolynomial.induction_on with
  | C c => exact φ.range.algebraMap_mem c
  | add _ _ h g => exact φ.range.add_mem h g
  | mul_X _ i h => exact φ.range.mul_mem h (hh i)

theorem chart_equiv {α β γ : E} (hα : α^2 = algebraMap F E a)
    (hβ : β^2 = algebraMap F E b) (hγ : α*β*γ = 1) :
    Nonempty ((E ⊗[F] Three a b) ≃ₐ[E] MvPolynomial (Fin 3) E) := by
  let : CharP E 2 := (Algebra.charP_iff F E 2).mp inferInstance
  let B := E ⊗[F] Three a b
  let U := MvPolynomial (Fin 3) E
  let i : Three a b →ₐ[F] B := includeRight
  let k : E →+* U := C
  have hC (x : F) (δ : E) (h : δ^2 = algebraMap F E x) :
      k δ ^ 2 = algebraMap F U x := by
    rw [← map_pow,h,MvPolynomial.algebraMap_apply]
  have hr : threefold a b (freeChart (k α) (k β) (k γ) X) = 0 := by
    rw [root_relation (hC _ _ hα) (hC _ _ hβ),chart_root (by
      rw [← map_mul,← map_mul,hγ,map_one])]
    rfl
  obtain ⟨f,hf⟩ := chart_point _ hr
  let φ : B →ₐ[E] U := AlgHom.liftEquiv F E _ _ f
  have hφ (x) : φ (i x) = f x := by
    change (AlgHom.liftEquiv F E _ _ f) (1 ⊗ₜ[F] x) = _
    rw [AlgHom.liftEquiv_tmul,one_smul]
  let : Nontrivial B := φ.toRingHom.domain_nontrivial
  let : CharP B 2 := (Algebra.charP_iff E B 2).mp inferInstance
  obtain ⟨ψ,hψ⟩ := chart_lift (A := B) hα hβ hγ i f hf
  have h₁ : ψ.comp φ = AlgHom.id E B := by
    apply Algebra.TensorProduct.ext_ring
    apply AlgHom.ext
    intro x
    change ψ (φ (i x)) = i x
    rw [hφ,hψ]
  have hi : Function.Injective φ := Function.LeftInverse.injective (g := ψ) (f := φ)
    (fun x => DFunLike.congr_fun h₁ x)
  have ho : Function.Surjective φ := chart_onto (A := B) hγ φ (i ∘ universal a b)
    (fun z => (hφ _).trans (hf z))
  exact ⟨AlgEquiv.ofBijective φ ⟨hi,ho⟩⟩

end
end PhaseTwo.ManuscriptChow
