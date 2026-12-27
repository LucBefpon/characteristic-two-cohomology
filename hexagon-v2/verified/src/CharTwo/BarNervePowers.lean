import CharTwo.Distribution

/-!
# Products of affine group schemes
The coordinate ring of the zero-fold power is the ground field. Each
additional factor contributes one tensor factor. Tuples of points on
every test algebra are represented with the indicated order of slots.
-/
namespace CharTwo.Bar.Nerve
noncomputable section
open scoped TensorProduct
open AffineGroup
open Algebra.TensorProduct (includeLeft includeRight productMap productMap_apply_tmul)
variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] {G : AffineGroup K A}

structure Coord (K : Type) [Field K] where
  carrier : Type
  [ring : CommRing carrier]
  [alg : Algebra K carrier]

attribute [instance] Coord.ring Coord.alg

def power (K A : Type) [Field K] [CommRing A] [Algebra K A] : ℕ → Coord K
  | 0 => ⟨K⟩
  | n+1 => ⟨A ⊗[K] (power K A n).carrier⟩

/-- Coordinate ring of the ordered power with n factors. -/
abbrev Power (K A : Type) [Field K] [CommRing A] [Algebra K A] (n : ℕ) :=
  (power K A n).carrier

/-- Evaluate the coordinate ring on a tuple of points. -/
def atList : (l : List (G.Point R)) → Power K A l.length →ₐ[K] R
  | [] => Algebra.ofId K R
  | x :: l => productMap x.eval (atList l)

def atTuple {n : ℕ} (l : List (G.Point R)) (h : l.length = n) : Power K A n →ₐ[K] R :=
  h ▸ atList l

@[simp] theorem atTuple_rfl (l : List (G.Point R)) : atTuple l rfl = atList l := rfl

theorem atTuple_cons {n : ℕ} (x : G.Point R) (l : List (G.Point R)) (h : l.length = n)
    (h' : (x::l).length = n+1) : atTuple (x::l) h' = productMap x.eval (atTuple l h) := by
  subst n
  rfl

def tuple (G : AffineGroup K A) : (n : ℕ) → (Power K A n →ₐ[K] R) → List (G.Point R)
  | 0, _ => []
  | n+1, a => ⟨a.comp includeLeft⟩ :: tuple G n (a.comp includeRight)

@[simp] theorem tuple_length (n : ℕ) (a : Power K A n →ₐ[K] R) :
    (tuple G n a).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tuple, ih]

theorem product_left (a : A →ₐ[K] S) (b : R →ₐ[K] S) :
    (productMap a b).comp includeLeft = a := by
  ext x
  rw [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply, productMap_apply_tmul,
    map_one, mul_one]

theorem product_right (a : A →ₐ[K] S) (b : R →ₐ[K] S) :
    (productMap a b).comp includeRight = b := by
  ext x
  rw [AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply, productMap_apply_tmul,
    map_one, one_mul]

theorem product_split (a : A ⊗[K] R →ₐ[K] S) :
    productMap (a.comp includeLeft) (a.comp includeRight) = a :=
  Algebra.TensorProduct.ext (product_left _ _) (product_right _ _)

theorem atTuple_tuple (n : ℕ) (a : Power K A n →ₐ[K] R) :
    atTuple (tuple G n a) (tuple_length n a) = a := by
  induction n with
  | zero =>
    apply AlgHom.ext
    intro c
    exact (a.commutes c).symm
  | succ n ih =>
    simp only [tuple]
    rw [atTuple_cons _ _ (tuple_length n _), ih]
    exact product_split a

theorem tuple_atList (l : List (G.Point R)) :
    tuple G l.length (atList l) = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change (⟨(productMap x.eval (atList l)).comp includeLeft⟩ : G.Point R) ::
      tuple G l.length ((productMap x.eval (atList l)).comp includeRight) = x :: l
    rw [product_left, product_right, ih]

/-- Representability on arbitrary commutative test algebras. -/
def pointsEquiv (G : AffineGroup K A) (R : Type) [CommRing R] [Algebra K R] (n : ℕ) :
    (Power K A n →ₐ[K] R) ≃ List.Vector (G.Point R) n where
  toFun a := ⟨tuple G n a, tuple_length n a⟩
  invFun l := atTuple l.val l.prop
  left_inv := atTuple_tuple n
  right_inv := by
    rintro ⟨l,hl⟩
    subst n
    exact Subtype.ext (tuple_atList l)

/-- The usual function-indexed description of a point on a power. -/
def powersEquiv (G : AffineGroup K A) (R : Type) [CommRing R] [Algebra K R] (n : ℕ) :
    (Power K A n →ₐ[K] R) ≃ (Fin n → G.Point R) :=
  (pointsEquiv G R n).trans (Equiv.vectorEquivFin _ n)

theorem tuple_comp (n : ℕ) (a : Power K A n →ₐ[K] R) (b : R →ₐ[K] S) :
    tuple G n (b.comp a) = (tuple G n a).map (Point.extend b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tuple, tuple, List.map_cons, ← ih]
    rfl

theorem atTuple_map {n : ℕ} (l : List (G.Point R)) (h : l.length = n)
    (b : R →ₐ[K] S) (h' : (l.map (Point.extend b)).length = n) :
    atTuple (l.map (Point.extend b)) h' = b.comp (atTuple l h) := by
  apply (pointsEquiv G S n).injective
  apply Subtype.ext
  subst n
  change tuple G _ _ = tuple G _ _
  rw [tuple_comp, atTuple_rfl, tuple_atList]
  exact congrArg Subtype.val ((pointsEquiv G S l.length).apply_symm_apply
    ⟨l.map (Point.extend b),h'⟩)


end
end CharTwo.Bar.Nerve
