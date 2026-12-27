import CharTwo.LocalQuotient

/-!
# Morphisms of restricted quadratic fields

This interface also covers a centralizer quotient without choosing an
embedding into an associative algebra. The value formula is an exact
specification because the vector field is homogeneous quadratic.
-/

namespace CharTwo.Local
noncomputable section
open MvPolynomial
set_option autoImplicit false

structure Law (K W I : Type) [Field K] [AddCommGroup W] [Module K W] where
  basis : Module.Basis I K W
  sq : W → W
  D : Differential K (Q I K)
  quadratic : Vertex.Quadratic D
  value : ∀ w i, aeval (basis.repr w) (D.d (X i)) = basis.repr (sq w) i

namespace Law
variable {K W U V I J L : Type} [Field K]
    [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    (P : Law K W I) (S : Law K U J) (T : Law K V L)

def atVector (w : W) : Q I K →ₐ[K] K := aeval (P.basis.repr w)

theorem atVector_X (w : W) (i : I) : P.atVector w (X i) = P.basis.repr w i := aeval_X _ _

theorem atVector_C (w : W) (c : K) : P.atVector w (C c) = c := aeval_C _ _

theorem zeroOf (x : W) (hx : P.sq x = 0) : Vertex.ZeroOf P.D (P.basis.repr x) := by
  intro i
  rw [P.value, hx, map_zero, Finsupp.zero_apply]

def point (x : W) (hx : P.sq x = 0) : P.D.H →ₐ[K] K := Vertex.pointEval (P.zeroOf x hx)

theorem point_cls (x : W) (hx : P.sq x = 0) (z : P.D.cycles) :
    P.point x hx (P.D.cls z) = P.atVector x z.val := rfl

theorem ext [Finite I] {n : ℕ} (hn : n ≤ 2) {p q : Q I K} (hp : p.IsHomogeneous n)
    (hq : q.IsHomogeneous n) (h : ∀ w, P.atVector w p = P.atVector w q) : p = q := by
  apply small_degree_ext hn hp hq
  intro y
  obtain ⟨w,rfl⟩ := P.basis.equivFun.surjective y
  exact h w

variable [Fintype I]

def linear (f : W →ₗ[K] K) : Q I K := ∑ i, X i * C (f (P.basis i))

theorem linear_hom (f : W →ₗ[K] K) : (P.linear f).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro i _
  exact (isHomogeneous_X K i).mul (isHomogeneous_C _ _)

theorem linear_eval (w : W) (f : W →ₗ[K] K) : P.atVector w (P.linear f) = f w := by
  simpa only [linear, map_sum, map_mul, atVector_X, atVector_C, map_smul, smul_eq_mul]
    using congrArg f (P.basis.sum_repr w)

theorem d_linear (w : W) (f : W →ₗ[K] K) :
    P.atVector w (P.D.d (P.linear f)) = f (P.sq w) := by
  rw [← P.linear_eval (P.sq w) f, linear, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : P.D.d (C (f (P.basis i))) = 0 := Derivation.map_algebraMap _ _
  have hv : P.atVector w (P.D.d (X i)) = P.basis.repr (P.sq w) i := P.value _ _
  rw [Differential.product, he, mul_zero, zero_add, map_mul, map_mul, hv, atVector_C,
    atVector_C, atVector_X, mul_comm]

def pull (u : W →ₗ[K] U) : Q J K →ₐ[K] Q I K :=
  aeval (fun j => P.linear ((S.basis.coord j).comp u))

theorem pull_X (u : W →ₗ[K] U) (j : J) :
    P.pull S u (X j) = P.linear ((S.basis.coord j).comp u) := aeval_X _ _

theorem pull_hom (u : W →ₗ[K] U) {n : ℕ} {p : Q J K} (hp : p.IsHomogeneous n) :
    (P.pull S u p).IsHomogeneous n :=
  map_homogeneous _ (fun j => by rw [pull_X]; exact P.linear_hom _) hp

theorem pull_eval (u : W →ₗ[K] U) (w : W) (p : Q J K) :
    P.atVector w (P.pull S u p) = S.atVector (u w) p := by
  have he : (P.atVector w).comp (P.pull S u) = S.atVector (u w) := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [AlgHom.comp_apply, pull_X, linear_eval, atVector_X, LinearMap.comp_apply,
      Module.Basis.coord_apply]
  exact DFunLike.congr_fun he p

theorem pull_id : P.pull P LinearMap.id = AlgHom.id K (Q I K) := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.id_apply]
  apply P.ext (by decide : 1 ≤ 2) (P.pull_hom _ _ (isHomogeneous_X _ _)) (isHomogeneous_X _ _)
  intro w
  rw [P.pull_eval, LinearMap.id_apply]

theorem pull_comp [Fintype J] (u : W →ₗ[K] U) (v : U →ₗ[K] V) :
    (P.pull S u).comp (S.pull T v) = P.pull T (v.comp u) := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply]
  apply P.ext (by decide : 1 ≤ 2) (P.pull_hom _ _ (S.pull_hom _ _ (isHomogeneous_X _ _)))
    (P.pull_hom _ _ (isHomogeneous_X _ _))
  intro w
  rw [P.pull_eval, P.pull_eval, S.pull_eval, LinearMap.comp_apply]

/-- A scaled square-compatible map, also allowing nonzero dilations. -/
def Scaled (u : W →ₗ[K] U) (c : K) := ∀ w, S.sq (u w) = c • u (P.sq w)

variable {P S}

theorem Scaled.chain_X {u : W →ₗ[K] U} {c : K} (h : P.Scaled S u c) (j : J) :
    P.pull S u (S.D.d (X j)) = c • P.D.d (P.pull S u (X j)) := by
  apply P.ext (le_refl 2) (P.pull_hom S u (S.quadratic j))
  · rw [Algebra.smul_def, ← C_eq_algebraMap, mul_comm]
    exact (derivation_homogeneous _ 1 P.quadratic (P.pull_hom S u (isHomogeneous_X _ _))).mul
      (isHomogeneous_C _ _)
  · intro w
    rw [P.pull_eval, pull_X, map_smul, P.d_linear]
    change aeval (S.basis.repr (u w)) (S.D.d (X j)) = _
    rw [S.value, h w, map_smul, Finsupp.smul_apply, LinearMap.comp_apply, Module.Basis.coord_apply]

theorem Scaled.chain {u : W →ₗ[K] U} {c : K} (h : P.Scaled S u c) (p : Q J K) :
    P.pull S u (S.D.d p) = c • P.D.d (P.pull S u p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [C_eq_algebraMap, AlgHom.commutes, Derivation.map_algebraMap,
      Derivation.map_algebraMap, map_zero, smul_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add, smul_add]
  | mul_X p i hp =>
    rw [Differential.product, map_add, map_mul, map_mul, h.chain_X, hp, map_mul,
      Differential.product, smul_add, mul_smul_comm, mul_smul_comm]

end Law
end
end CharTwo.Local

namespace CharTwo.Restricted
noncomputable section
open Local
variable {K W V ι I J : Type} [Field K] [AddCommGroup W] [Module K W]
    [NonUnitalRing V] [Module K V] [IsScalarTower K V V] [SMulCommClass K V V] [CharP K 2]
    (P : Restricted K W V ι)

def law [Fintype ι] : Law K W ι :=
  ⟨P.basis,P.squareMap,P.D,P.quadratic,P.atVector_d_X⟩

def quotientLaw (x : W) (hx : P.squareMap x = 0)
    [Fintype I] [Fintype J] (B : Operator.Bases (P.central x hx) I J) (hs : P.Stable x) :
    Law K (P.central x hx).Residue J :=
  ⟨B.res,P.residueSq x hx,P.quotientD x hx B hs,
    P.quotient_quadratic x hx B hs,P.quotient_X x hx B hs⟩

end
end CharTwo.Restricted
