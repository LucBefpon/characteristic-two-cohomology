import CharTwo.BarNerveReducedPoints

/-!
# Parameterized substitution of scheme points
For a family with parameter ring P and a point v with coefficients in R,
the substituted coordinate on a power is a genuine tensor over R. Its
universal property computes the result after every map from R.
-/
namespace CharTwo.Bar.Nerve
noncomputable section
open scoped TensorProduct
open AffineGroup
open Algebra.TensorProduct (includeLeft includeRight productMap productMap_apply_tmul)
variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] {G : AffineGroup K A}
variable {P T : Type} [CommRing P] [Algebra K P] [CommRing T] [Algebra K T]
  (φ : A →ₐ[K] A ⊗[K] P) (v : P →ₐ[K] R)

/-- Substitute a point and a parameter in a family of maps. -/
def specialize (x : G.Point R) : G.Point R := ⟨(productMap x.eval v).comp φ⟩

theorem specialize_natural (x : G.Point R) (j : R →ₐ[K] S) :
    Point.extend j (specialize φ v x) = specialize φ (j.comp v) (Point.extend j x) := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  change j (productMap x.eval v (φ a)) =
    productMap (j.comp x.eval) (j.comp v) (φ a)
  generalize φ a = t
  induction t using TensorProduct.inductionOn with
  | tmul a b => rw [productMap_apply_tmul, map_mul, productMap_apply_tmul]; rfl
  | add s t hs ht => simp only [map_add, hs, ht]

/-- Keep the parameter and argument in separate tensor factors. -/
def over (x : G.Point S) : G.Point (R ⊗[K] S) :=
  specialize φ (includeLeft.comp v) (Point.extend includeRight x)

theorem over_eval (x : G.Point S) (a : A) :
    (over φ v x).eval a =
      productMap (includeRight.comp x.eval) (includeLeft.comp v) (φ a) := rfl

theorem specialize_over (x : G.Point S) (r : R →ₐ[K] T) (s : S →ₐ[K] T) :
    Point.extend (productMap r s) (over φ v x) =
      specialize φ (r.comp v) (Point.extend s x) := by
  rw [over, specialize_natural, Point.extend_extend, ← AlgHom.comp_assoc,
    product_left, product_right]

/-- The parameterized pullback of a regular function in degree n. -/
def familyCoeff (f : Regular G) (n : ℕ) : R ⊗[K] Power K A n :=
  f.eval ((tuple G n (AlgHom.id K (Power K A n))).map (over φ v))

theorem familyCoeff_point (f : Regular G) (n : ℕ) (r : R →ₐ[K] T)
    (s : Power K A n →ₐ[K] T) :
    productMap r s (familyCoeff φ v f n) =
      f.eval ((tuple G n s).map (specialize φ (r.comp v))) := by
  rw [familyCoeff, ← Regular.eval_natural, List.map_map]
  have h : (Point.extend (productMap r s)) ∘ (over φ v) =
      (specialize φ (r.comp v)) ∘ (Point.extend (G := G) s) :=
    funext fun x => specialize_over φ v x r s
  rw [h, ← List.map_map, ← tuple_comp, AlgHom.comp_id]

theorem familyCoeff_eval (f : Regular G) (r : R →ₐ[K] T) (l : List (G.Point T)) :
    productMap r (atList l) (familyCoeff φ v f l.length) =
      f.eval (l.map (specialize φ (r.comp v))) := by
  rw [familyCoeff_point, tuple_atList]

variable [Module.Finite K A]

theorem relative_point (x : G.Point S) (t : A ⊗[K] P) :
    productMap (includeRight.comp x.eval) (includeLeft.comp v) t -
      productMap (includeRight.comp (1 : G.Point S).eval) (includeLeft.comp v) t =
    ∑ i, v (slice (reducedFunctional G i).val.lin t) ⊗ₜ[K] x.eval (bvec K A i) := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht =>
    simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
    rw [add_sub_add_comm, hs, ht]
  | tmul a p =>
    rw [productMap_apply_tmul, productMap_apply_tmul]
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, mul_one, Point.one_eval, slice_tmul, map_smul]
    rw [← TensorProduct.tmul_sub, ← reduced_point, TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']

/-- Matrix condition on augmentation distributions. -/
def MatrixMatch {β : Type} [Fintype β] (b : Module.Basis β K (IdealSpace G))
    (q : IdealSpace G →ₗ[K] β → R) : Prop :=
  ∀ (x : IdealSpace G) (a : A), v (slice x.val.lin (φ a)) =
    ∑ j, q x j * algebraMap K R ((b j).val.lin a)

variable {β : Type} [Fintype β] (b : Module.Basis β K (IdealSpace G))
  (q : IdealSpace G →ₗ[K] β → R)

theorem relative_expand (h : MatrixMatch φ v b q) (h1 : over φ v (1 : G.Point S) = 1)
    (x : G.Point S) (a : A) :
    (over φ v x).eval a - algebraMap K (R ⊗[K] S) (G.ε a) =
      ∑ i, ∑ j, (q (reducedFunctional G i) j ⊗ₜ[K] x.eval (bvec K A i)) *
        algebraMap K (R ⊗[K] S) ((b j).val.lin a) := by
  rw [← Point.one_eval, ← h1, over_eval, over_eval, relative_point]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (q _ j), ← Algebra.smul_def, ← TensorProduct.smul_tmul',
    mul_comm, ← Algebra.smul_def]


end
end CharTwo.Bar.Nerve
