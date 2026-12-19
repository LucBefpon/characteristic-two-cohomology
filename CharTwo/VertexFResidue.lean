import CharTwo.VertexFPolynomialDual
import CharTwo.VertexResidueTrace

/-!
# A scalar residue trace on a polynomial normalization

Regularity gives a basis over the polynomial parameter ring without any
prior bound on its degree shifts. Specializing a cyclic generator of
the dual to the origin gives a nondegenerate multiplication pairing
on the Artinian quotient.
-/

noncomputable section
namespace CharTwo.Vertex.FRegular

open MvPolynomial Regular Free
set_option autoImplicit false

variable {σ K R : Type} [Field K] [CommRing R] [Algebra K R]
    [Fintype σ] {d N : ℕ} {H : ℤ → R → Prop} {r : σ → R}
    [Algebra (Poly σ K) R] (he : ∀ p : Poly σ K, algebraMap (Poly σ K) R p = aeval r p)
    (G : Grading (algebraMap K R) H)

include he G in
theorem module_basis [DecidableEq σ] (hd : 0 < d) (hr : ∀ i, H d (r i))
    [Module.Finite K (R ⧸ generated r Finset.univ)] (h : Chain r ∅)
    (ht : VanishAbove (generated r Finset.univ) H N) :
    ∃ (B : Type) (_ : Fintype B), Nonempty (Module.Basis B (Poly σ K) R) := by
  obtain ⟨B,hB,g,w,_,hg,hi,hs⟩ := bounded_residue G ht
  have hl : LinearIndependent (Poly σ K) g := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    rw [Presentation.smul_sum he] at hc
    have hz := h.combine_injective hi (hc.trans (map_zero _).symm)
    rw [hz]
    exact fun _ => rfl
  refine ⟨B,hB,⟨Module.Basis.mk hl ?_⟩⟩
  intro x hx₀
  clear hx₀
  have hx : x ∈ Submodule.span K (Set.range (word r g)) := by
    rw [show Submodule.span K (Set.range (word r g)) = ⊤ from span_of_residue G hd hr hg hs]
    trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨b,a⟩,rfl⟩ := hy
    have hx := Submodule.smul_mem (Submodule.span (Poly σ K) (Set.range g))
      (monomial a (1:K)) (Submodule.subset_span (Set.mem_range_self b))
    rwa [Algebra.smul_def,he,word_smul,one_smul] at hx
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul t x _ hx =>
    have hy := Submodule.smul_mem (Submodule.span (Poly σ K) (Set.range g)) (C t) hx
    rwa [Algebra.smul_def,he,aeval_C,← Algebra.smul_def] at hy

variable (m : R →ₗ[Poly σ K] Poly σ K)

include he in
omit [Fintype σ] in
theorem parameter (i : σ) (x : R) : m (r i * x) = X i * m x := by
  have hi : algebraMap (Poly σ K) R (X i) = r i := by rw [he,aeval_X]
  rw [← hi,← Algebra.smul_def,map_smul,smul_eq_mul]

def scalarTrace (he : ∀ p : Poly σ K, algebraMap (Poly σ K) R p = aeval r p) :
    R →ₗ[K] K where
  toFun x := constantCoeff (m x)
  map_add' x y := by rw [map_add,map_add]
  map_smul' c x := by
    change constantCoeff (m (c • x)) = c * constantCoeff (m x)
    have hc : algebraMap (Poly σ K) R (C c) = algebraMap K R c := by rw [he,aeval_C]
    rw [Algebra.smul_def,← hc,← Algebra.smul_def,map_smul,smul_eq_mul,map_mul,constantCoeff_C]

variable {B : Type} [Fintype B] (E : Module.Basis B (Poly σ K) R)

include he in
theorem scalarTrace_zero {x : R} (hx : x ∈ generated r Finset.univ) :
    scalarTrace m he x = 0 := by
  obtain ⟨a,ha⟩ := generated_sum hx
  change constantCoeff (m x) = 0
  rw [ha,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [parameter he,map_mul,constantCoeff_X,zero_mul]

include E he in
theorem scalarTrace_detect (hm : ∀ n : R →ₗ[Poly σ K] Poly σ K,
    ∃ a : R, ∀ x, n x = m (a*x)) (x : R) (hx : ∀ y, scalarTrace m he (x*y) = 0) :
    x ∈ generated r Finset.univ := by
  rw [← E.sum_repr x]
  apply Ideal.sum_mem
  intro i _
  obtain ⟨a,ha⟩ := hm (E.coord i)
  rw [Algebra.smul_def,he]
  apply Ideal.mul_mem_right
  apply Regular.eval_mem
  intro b hb
  have hb0 : b = 0 := Finsupp.ext fun i => hb i (Finset.mem_univ _)
  rw [hb0,← constantCoeff_eq,← Module.Basis.coord_apply,ha,mul_comm]
  exact hx a

include E he in
theorem residue_perfect (hm : ∀ n : R →ₗ[Poly σ K] Poly σ K,
    ∃ a : R, ∀ x, n x = m (a*x)) : Perfect K (generated r Finset.univ) :=
  ⟨scalarTrace m he,fun _ hx => scalarTrace_zero he m hx,scalarTrace_detect he m E hm⟩

end CharTwo.Vertex.FRegular
