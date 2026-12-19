import CharTwo.SymbolSmooth

/-!
# Identification of the transfer differential with restricted squaring

The equality is an identity of polynomial cochains. It follows by evaluating
products of distributions on the coproduct and comparing the corresponding
tensor expressions. No test on field-valued points is substituted for
polynomial equality.
-/

namespace CharTwo.AffineGroup
open Symbol MvPolynomial
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A B ι : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B]

/-- Expand the quadratic tensor operation in coordinates. -/
theorem pair_expansion [Fintype ι] (f : ι → A →ₗ[K] K) (x : ι → B) (L : A →ₗ[K] B)
    (hL : ∀ a, L a = ∑ i, x i * algebraMap K B (f i a)) (t : A ⊗[K] A) :
    pair L L t = ∑ i, ∑ j, x i * x j * algebraMap K B (pair (f i) (f j) t) := by
  induction t using TensorProduct.inductionOn with
  | add t u ht hu =>
    simp only [map_add, ht, hu, mul_add, Finset.sum_add_distrib]
  | tmul a b =>
    rw [pair_tmul, hL, hL b, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [pair_tmul, map_mul, mul_mul_mul_comm]

variable [CharP K 2] (G : AffineGroup K A)

/-- Evaluate a first-kernel augmentation distribution on a function. -/
def evalAug (a : A) : G.Aug →ₗ[K] K where
  toFun u := u.val.lin (G.π a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evalAug_generator (a : A) (x : G.lie) :
    G.evalAug a (G.generator x) = x.val.lin a := G.generator_π x a

theorem dual_generator (x : G.lie) :
    G.firstInclusion.dual (G.generator x).val = x.val :=
  Dual.ext fun a => G.generator_π x a

theorem evalAug_product (a : A) (x y : G.lie) :
    G.evalAug a (G.generator x * G.generator y) = pair x.val.lin y.val.lin (G.Δ a) := by
  change (G.firstInclusion.dual ((G.generator x).val * (G.generator y).val)).lin a =
    (x.val * y.val).lin a
  rw [map_mul, dual_generator, dual_generator]

variable [Algebra.FiniteType K A]

theorem linearJet_d (a : A) : G.polyD.d (G.linearJet a) = G.model.quad (G.evalAug a) := by
  rw [linearJet_apply, Restricted.d_linear]
  apply Restricted.quad_congr
  intro x
  rw [LinearMap.comp_apply, Restricted.proj_incl]
  exact (G.evalAug_generator a x).symm

theorem linearSymbol_expand (a : A) :
    G.linearSymbol a = ∑ i, G.fromPolynomial (X i) *
      algebraMap K G.Adic ((G.lieBasis i).val.lin a) := by
  rw [← G.fromPolynomial_linear, linearJet_apply, Restricted.linear, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul, C_eq_algebraMap, AlgHom.commutes]; rfl

theorem fromPolynomial_d_linear (a : A) :
    G.fromPolynomial (G.polyD.d (G.linearJet a)) = G.adicD.d (G.linearSymbol a) := by
  rw [linearJet_d, adicD_linear, conv_apply,
    pair_expansion (fun i => (G.lieBasis i).val.lin) (fun i => G.fromPolynomial (X i))
      G.linearSymbol G.linearSymbol_expand, Restricted.quad, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_mul, C_eq_algebraMap, AlgHom.commutes]
  exact congrArg (fun t => G.fromPolynomial (X i) * G.fromPolynomial (X j) *
    algebraMap K G.Adic t) (G.evalAug_product a (G.lieBasis i) (G.lieBasis j))

/-- The polynomial presentation is a morphism of differential algebras even
for a singular affine group scheme. -/
theorem fromPolynomial_chain (p : G.Q) :
    G.adicD.d (G.fromPolynomial p) = G.fromPolynomial (G.polyD.d p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [C_eq_algebraMap, AlgHom.commutes, Derivation.map_algebraMap,
      Derivation.map_algebraMap, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | mul_X x i hx =>
    have hi : G.adicD.d (G.fromPolynomial (X i)) = G.fromPolynomial (G.polyD.d (X i)) := by
      rw [fromPolynomial_X, ← G.fromPolynomial_d_linear, G.linearJet_coordLift]
    rw [map_mul, Differential.product, hi, hx, Differential.product, map_add, map_mul, map_mul]

theorem adicIso_chain (smooth : G.Smooth) (a : G.Adic) :
    G.polyD.d (G.adicIso smooth a) = G.adicIso smooth (G.adicD.d a) := by
  apply (G.fromPolynomial_bijective smooth).1
  rw [← fromPolynomial_chain, fromPolynomial_adicIso, fromPolynomial_adicIso]

/-- The inversion lemma of the puncture argument, in every order and for
every finite-type smooth affine group scheme over a field of characteristic two. -/
theorem inversion_d (smooth : G.Smooth) {q : ℕ} {a : A} (ha : a ∈ G.m ^ q) :
    G.polyD.d (G.initial smooth a ha) =
      G.initial smooth (a + G.σ a) (G.inversion_raises ha) := by
  exact (G.adicIso_chain smooth _).trans (congrArg (G.adicIso smooth) (G.adicD_term ha))

theorem initial_coord (smooth : G.Smooth) (i : G.Index) :
    G.initial smooth (G.coordLift i) (show G.coordLift i ∈ G.m ^ 1 from
      by rw [pow_one]; exact G.coordLift_mem i) = X i := by
  exact (congrArg (G.adicIso smooth) (G.coordLift_term i).symm).trans
    (G.adicIso_fromPolynomial smooth (X i))

end
end CharTwo.AffineGroup
