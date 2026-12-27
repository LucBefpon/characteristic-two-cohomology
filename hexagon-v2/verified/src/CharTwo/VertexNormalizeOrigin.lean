import CharTwo.VertexConeNormalize

/-!
# The fiber over zero and the squared normalization coordinates

A finite family of linear parameters on a cone cuts out just the
vertex. The argument specializes a monic integral equation along
dilations. Squaring the normalization coordinates preserves their
algebraic independence.
-/

noncomputable section
namespace CharTwo.Vertex.Normalize

open MvPolynomial
set_option autoImplicit false

variable {σ K A : Type} [Field K] [CommRing A] [Algebra K A]
  {L : Submodule K A} {w : σ → A} [IsAlgClosed K]

theorem Normalized.over_origin (h : Normalized L w) (hs : Scales L)
    (f : A →ₐ[K] K) (hf : ∀ i, f (w i) = 0) {x : A} (hx : x ∈ L) : f x = 0 := by
  by_contra hx'
  let b := aeval (R := K) w
  let := b.toRingHom.toAlgebra
  let : Module.Finite (Poly σ K) A := h.2.2
  obtain ⟨p,hp,he⟩ := IsIntegral.of_finite (Poly σ K) x
  let e := (aeval (R := K) (0 : σ → K)).toRingHom
  apply (hp.map e).ne_zero
  apply Polynomial.funext
  intro a
  obtain ⟨g,hg⟩ := hs f (a / f x)
  have hgx : g x = a := by rw [hg _ hx,div_mul_cancel₀ _ hx']
  have hcomp : g.comp b = aeval (0 : σ → K) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,show b = aeval (R := K) w from rfl,aeval_X,aeval_X,
      hg _ (h.1 i),hf,mul_zero]
    rfl
  have heq : g.toRingHom.comp (algebraMap (Poly σ K) A) = e :=
    congrArg AlgHom.toRingHom hcomp
  have ht := congrArg g.toRingHom he
  rw [Polynomial.hom_eval₂,heq,map_zero,show g.toRingHom x = a from hgx] at ht
  rw [Polynomial.eval_map,Polynomial.eval_zero]
  exact ht

variable [Finite σ]

/-- Injectivity of the substitution of squared variables. -/
theorem squares_injective :
    Function.Injective (aeval (R := K) (fun i : σ => (X i : Poly σ K)^2)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  by_contra h
  obtain ⟨c,hc⟩ := nonzero_value h
  obtain ⟨d,hd⟩ := Classical.axiomOfChoice fun i =>
    IsAlgClosed.exists_pow_nat_eq (c i) (by decide : 0 < 2)
  have he : (aeval d).comp (aeval (fun i : σ => (X i : Poly σ K)^2)) = aeval (R := K) c := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,aeval_X,aeval_X,map_pow,aeval_X,hd i]
  apply hc
  rw [← he,AlgHom.comp_apply,hf,map_zero]

theorem Normalized.square_injective (h : Normalized L w) :
    Function.Injective (aeval (R := K) (fun i => w i^2)) := by
  have he : (aeval w).comp (aeval (fun i : σ => (X i : Poly σ K)^2)) =
      aeval (R := K) (fun i => w i^2) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,aeval_X,aeval_X,map_pow,aeval_X]
  rw [← he]
  exact h.2.1.comp squares_injective

end CharTwo.Vertex.Normalize
