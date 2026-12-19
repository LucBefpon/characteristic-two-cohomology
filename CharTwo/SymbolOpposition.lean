import CharTwo.SymbolPeterWeyl

/-!
# Separating the self-dual rows and the pairs exchanged by opposition

Given an enumeration of the two kinds of weights, this file converts
the ordinary two-sided row maps into exactly the quotient maps required
for the tensor-flip calculation. The transposition of functions gives
the involution law on every summand.
-/
namespace CharTwo.AffineGroup.BigCell
open Symbol
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A Λ : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {W : Weights K (G.Point K) Λ} {r : Doubled W}

/-- The self-dual rows and one ordered pair for every two-element orbit. -/
def allPairs (r : Doubled W) (m : ℕ) {J : Type} (p : J → Λ × Λ) :
    r.Index m ⊕ J ⊕ J → Λ × Λ :=
  Sum.elim (fun i => (r.half m i,r.half m i)) (Sum.elim p (fun j => (p j).swap))

structure Opposition (r : Doubled W) where
  Other : ℕ → Type
  finite : ∀ m, Fintype (Other m)
  pair : ∀ m, Other m → Λ × Λ
  heights : ∀ m j, W.ht (pair m j).1 + W.ht (pair m j).2 = 2*m
  distinct : ∀ m, Function.Injective (allPairs r m (pair m))

attribute [instance] Opposition.finite

namespace Opposition
variable (o : Opposition r) (B : BigCell W)

def list : Rows B.weights where
  Index m := r.Index m ⊕ o.Other m ⊕ o.Other m
  finite _ := inferInstance
  wt m := allPairs r m (o.pair m)
  height m := by
    rintro (i|j|j)
    · change W.ht (r.half m i) + W.ht (r.half m i) = _
      rw [r.half_height,two_mul]
    · exact o.heights m j
    · change W.ht (o.pair m j).2 + W.ht (o.pair m j).1 = _
      rw [add_comm]
      exact o.heights m j
  distinct := o.distinct

abbrev Self (r : Doubled W) (m : ℕ) (i : r.Index m) := ↥(G.Induced W (r.half m i))

abbrev Remainder (m : ℕ) := ∀ j, Factor W (o.pair m j)

abbrev Target (m : ℕ) := Flip.Blocks K (Self r m) (o.Remainder m)

def arrange (m : ℕ) : B.FactorsAt (o.list B) m →ₗ[K] o.Target m where
  toFun x := (fun i => x (.inl i),fun j => x (.inr (.inl j)),
    fun j => TensorProduct.comm K _ _ (x (.inr (.inr j))))
  map_add' x y := Prod.ext rfl (Prod.ext rfl (funext fun j => map_add (TensorProduct.comm K _ _) (x (.inr (.inr j))) (y (.inr (.inr j)))))
  map_smul' c x := Prod.ext rfl (Prod.ext rfl (funext fun j => map_smul (TensorProduct.comm K _ _) c (x (.inr (.inr j)))))

def unpack (m : ℕ) (x : o.Target m) : B.FactorsAt (o.list B) m := by
  rintro (i|j|j)
  · exact x.1 i
  · exact x.2.1 j
  · exact TensorProduct.comm K _ _ (x.2.2 j)

theorem arrange_unpack (m : ℕ) (x : o.Target m) : o.arrange B m (o.unpack B m x) = x :=
  Prod.ext rfl (Prod.ext rfl (funext fun j =>
    (TensorProduct.comm K _ _).symm_apply_apply (x.2.2 j)))

theorem unpack_arrange (m : ℕ) (x : B.FactorsAt (o.list B) m) :
    o.unpack B m (o.arrange B m x) = x := by
  funext j
  rcases j with i|j|j
  · rfl
  · rfl
  · exact (TensorProduct.comm K _ _).symm_apply_apply _

def packing (m : ℕ) : B.FactorsAt (o.list B) m ≃ₗ[K] o.Target m :=
  LinearEquiv.ofBijective (o.arrange B m)
    ⟨Function.LeftInverse.injective (o.unpack_arrange B m),
      Function.RightInverse.surjective (o.arrange_unpack B m)⟩

variable [∀ i, Module.Finite K (G.Induced W i)]

def project (m : ℕ) : (B.stages (m+1)).space →ₗ[K] o.Target m :=
  (o.arrange B m).comp (B.rows (o.list B) m)

theorem project_swap (m : ℕ) (x : (B.stages (m+1)).space) :
    Flip.swap K (Self r m) (o.Remainder m) (o.project B m x) =
      o.project B m ((B.stages (m+1)).act x) := by
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
  · let k : (o.list B).Index m := .inl i
    exact (B.component_inv _ ((o.list B).height m k) ((o.list B).height m k) x).symm
  · let k : (o.list B).Index m := .inr (.inl j)
    let l : (o.list B).Index m := .inr (.inr j)
    exact (B.component_inv _ ((o.list B).height m k) ((o.list B).height m l) x).symm
  · let k : (o.list B).Index m := .inr (.inl j)
    let l : (o.list B).Index m := .inr (.inr j)
    have he := B.component_inv _ ((o.list B).height m l) ((o.list B).height m k) x
    change B.component _ ((o.list B).height m k) x =
      TensorProduct.comm K _ _ (B.component _ ((o.list B).height m l) ((B.stages (m+1)).act x))
    rw [he]
    exact ((TensorProduct.comm K _ _).symm_apply_apply _).symm

def quotient (hc : B.Covers (o.list B)) (hl : B.Lower (o.list B)) (m : ℕ) :
    Stage.Projection (C := o.Target m) (B.stages m) (B.stages (m+1)) (Flip.swap K (Self r m) (o.Remainder m)) where
  le := B.decomposition.level_mono (show heightCut m ≤ heightCut (m+1) by unfold heightCut; omega)
  p := o.project B m
  surjective := (o.packing B m).surjective.comp (B.rows_onto hc hl m)
  kernel x := by
    change o.packing B m (B.rows (o.list B) m x) = 0 ↔ _
    rw [← map_zero (o.packing B m),(o.packing B m).injective.eq_iff]
    exact B.rows_kernel hc m x
  intertwine := o.project_swap B m

end Opposition
end
end CharTwo.AffineGroup.BigCell
