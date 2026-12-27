import CharTwo.VertexFCartier
import CharTwo.VertexFCyclic

/-!
# Cyclic relative dual with the polynomial trace

The scalar Cartier pairing represents each twisted functional on the
polynomial basis vectors and hence lifts the functional on the entire
finite free algebra.
-/

noncomputable section
namespace CharTwo.Vertex.FRegular
set_option autoImplicit false

variable {S R B K σ : Type} [CommRing S] [CommRing R] [Fintype B] {f : R →+ R}
    [Field K] [Fintype σ] [CharP K 2] [IsAlgClosed K]

section
variable [Algebra S R]

def component (m : R →ₗ[S] S) (f : R →+ R) (u : R) : S →+ S :=
  AddMonoidHom.mk' (fun s => m (f (s • u))) (by intro x y;rw [add_smul,map_add,map_add])

theorem component_linear (hf : FLinear 1 f) (m : R →ₗ[S] S) (u : R) :
    FLinear 1 (component m f u) := by
  intro s t
  change m (f ((s^2*t) • u)) = s*m (f (t • u))
  rw [mul_smul,Algebra.smul_def,map_pow,hf.square,← Algebra.smul_def,map_smul,smul_eq_mul]

end

variable [Algebra (Poly σ K) R] (E : Module.Basis B (Poly σ K) R)

include E in
theorem polynomial_lifts (hf : FLinear 1 f) : Lifts (cartier K σ) f := by
  classical
  intro m
  choose a ha using fun i => cartier_rep (component_linear hf m (E i))
  let p := E.constr (Poly σ K) a
  refine ⟨p,fun x => ?_⟩
  rw [← E.sum_repr x,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,show p (E i) = a i from E.constr_basis _ _ _,smul_eq_mul,mul_comm]
  exact ha _ _

include E in
theorem polynomial_cyclic [CharP R 2] [IsDomain R] (hf : Exhaustive f) :
    ∃ m : R →ₗ[Poly σ K] Poly σ K, (∀ x, cartier K σ (m x) = m (f x)) ∧
      ∀ n : R →ₗ[Poly σ K] Poly σ K, ∃ a : R, ∀ x, n x = m (a*x) :=
  cyclic E hf cartier_linear (polynomial_lifts E hf.linear)

end CharTwo.Vertex.FRegular
