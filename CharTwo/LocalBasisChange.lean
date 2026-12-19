import CharTwo.LocalCentralizer
import CharTwo.LocalSmallDegree
import CharTwo.LocalChart

/-!
# Basis change on restricted polynomial cochains

A basis change acts on linear forms by the identity of the dual
space. It commutes with the differential by the square formula.
Homogeneous quadratic determination works in every characteristic-two
field, including the prime field.
-/

namespace CharTwo.Restricted
noncomputable section
open Local MvPolynomial
set_option autoImplicit false
variable {K W V ι κ : Type} [Field K] [AddCommGroup W] [Module K W]
    [NonUnitalRing V] [Module K V] (P : Restricted K W V ι)

def rebase (b : Module.Basis κ K W) : Restricted K W V κ :=
  ⟨b, P.incl, P.inj, P.square⟩

theorem rebase_sq (b : Module.Basis κ K W) (w : W) :
    (P.rebase b).squareMap w = P.squareMap w := by
  apply P.inj
  exact ((P.rebase b).incl_squareMap w).trans (P.incl_squareMap w).symm

theorem vector_ext [Finite ι] {n : ℕ} (hn : n ≤ 2) {p q : Q ι K}
    (hp : p.IsHomogeneous n) (hq : q.IsHomogeneous n)
    (h : ∀ w, P.atVector w p = P.atVector w q) : p = q := by
  apply small_degree_ext hn hp hq
  intro y
  obtain ⟨w,rfl⟩ := P.basis.equivFun.surjective y
  exact h w

variable [Fintype ι] [Fintype κ] (S : Restricted K W V κ)

theorem linear_hom (f : W →ₗ[K] K) : (P.linear f).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro i _
  exact (isHomogeneous_X K i).mul (isHomogeneous_C _ _)

def changeTo : Q ι K →ₐ[K] Q κ K := aeval (fun i => S.linear (P.basis.coord i))

omit [Fintype ι] in
theorem changeTo_X (i : ι) : P.changeTo S (X i) = S.linear (P.basis.coord i) :=
  aeval_X _ _

omit [Fintype ι] in
theorem changeTo_hom {n : ℕ} {p : Q ι K} (hp : p.IsHomogeneous n) :
    (P.changeTo S p).IsHomogeneous n :=
  map_homogeneous _ (fun i => by rw [changeTo_X]; exact S.linear_hom _) hp

omit [Fintype ι] in
theorem changeTo_eval (w : W) (p : Q ι K) :
    S.atVector w (P.changeTo S p) = P.atVector w p := by
  have h : (S.atVector w).comp (P.changeTo S) = P.atVector w := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, changeTo_X, atVector_linear, atVector_X, Module.Basis.coord_apply]
  exact DFunLike.congr_fun h p

theorem changeTo_linear (f : W →ₗ[K] K) : P.changeTo S (P.linear f) = S.linear f := by
  apply S.vector_ext (by decide : 1 ≤ 2) (P.changeTo_hom S (P.linear_hom _)) (S.linear_hom _)
  intro w
  rw [changeTo_eval, atVector_linear, atVector_linear]

theorem changeTo_comp : (P.changeTo S).comp (S.changeTo P) = AlgHom.id K (Q κ K) := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply, changeTo_X, changeTo_linear, linear_coord, AlgHom.id_apply]

def basisEquiv : Q ι K ≃ₐ[K] Q κ K :=
  AlgEquiv.ofAlgHom (P.changeTo S) (S.changeTo P) (P.changeTo_comp S) (S.changeTo_comp P)

variable [IsScalarTower K V V] [SMulCommClass K V V] [CharP K 2]

theorem zeroOf (x : W) (hx : P.squareMap x = 0) :
    Vertex.ZeroOf P.D (P.basis.repr x) := by
  intro i
  change P.atVector x (P.D.d (X i)) = 0
  rw [← P.linear_coord i, atVector_d_linear, hx, map_zero]

theorem changeTo_chain_X (h : ∀ w, S.squareMap w = P.squareMap w) (i : ι) :
    S.D.d (P.changeTo S (X i)) = P.changeTo S (P.D.d (X i)) := by
  rw [changeTo_X]
  apply S.vector_ext (le_refl 2) _ (P.changeTo_hom S (P.quadratic i))
  · intro w
    rw [changeTo_eval, atVector_d_linear, h, ← P.linear_coord i, atVector_d_linear]
  · rw [S.d_linear]
    exact S.quad_homogeneous _

theorem changeTo_chain (h : ∀ w, S.squareMap w = P.squareMap w) (p : Q ι K) :
    S.D.d (P.changeTo S p) = P.changeTo S (P.D.d p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [C_eq_algebraMap, AlgHom.commutes, Derivation.map_algebraMap,
      Derivation.map_algebraMap, map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p i hp =>
    rw [map_mul, Differential.product, hp, changeTo_chain_X _ _ h, Differential.product,
      map_add, map_mul, map_mul]

/-- First change basis and then translate to the chosen zero. -/
def chartTo (h : ∀ w, S.squareMap w = P.squareMap w) (x : W) (hx : P.squareMap x = 0) :
    Chart (P.zeroOf x hx) (centered S.quadratic (S.zeroOf x ((h x).trans hx))) where
  u := {
    e := (P.basisEquiv S).trans (coordinateChange (S.basis.repr x))
    chain p := by
      exact (centered_chain S.quadratic (S.zeroOf x ((h x).trans hx)) (P.changeTo S p)).trans
        (congrArg (translate (S.basis.repr x)) (P.changeTo_chain S h p)) }
  point p := (translate_origin (S.basis.repr x) (P.changeTo S p)).trans (P.changeTo_eval S x p)

end
end CharTwo.Restricted
