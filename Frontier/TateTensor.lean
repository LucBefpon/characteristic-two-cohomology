import Frontier.TateExact

/-! # The tensor-square flip and the Frobenius-semilinear diagonal -/
namespace Frontier.Tate
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped TensorProduct

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

def coeff (b : Module.Basis ι K V) (x : V ⊗[K] V) (i j : ι) : K :=
  (b.tensorProduct b).repr x (i,j)

theorem coeff_ext (b : Module.Basis ι K V) {x y : V ⊗[K] V}
    (h : ∀ i j, coeff b x i j = coeff b y i j) : x = y := by
  apply (b.tensorProduct b).repr.injective
  apply Finsupp.ext
  rintro ⟨i, j⟩
  exact h i j

theorem coeff_add (b : Module.Basis ι K V) (x y : V ⊗[K] V) (i j : ι) :
    coeff b (x + y) i j = coeff b x i j + coeff b y i j := by
  unfold coeff
  rw [map_add, Finsupp.add_apply]

theorem flip_pure (x y : V) : flip K V (x ⊗ₜ[K] y) = y ⊗ₜ[K] x :=
  TensorProduct.comm_tmul K V V x y

theorem coeff_flip (b : Module.Basis ι K V) (x : V ⊗[K] V) (i j : ι) :
    coeff b (flip K V x) i j = coeff b x j i := by
  induction x using TensorProduct.inductionOn with
  | tmul v w =>
    rw [flip_pure]
    unfold coeff
    rw [Module.Basis.tensorProduct_repr_tmul_apply,
      Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  | add x y hx hy => rw [map_add, coeff_add, coeff_add, hx, hy]

theorem flip_map (g : V →ₗ[K] V) (x : V ⊗[K] V) :
    flip K V (TensorProduct.map g g x) = TensorProduct.map g g (flip K V x) := by
  induction x using TensorProduct.inductionOn with
  | tmul v w => rw [TensorProduct.map_tmul, flip_pure, flip_pure, TensorProduct.map_tmul]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

variable [Fintype ι]

def tensorOf (b : Module.Basis ι K V) (f : ι → ι → K) : V ⊗[K] V :=
  (b.tensorProduct b).equivFun.symm (fun ij => f ij.1 ij.2)

theorem coeff_tensorOf (b : Module.Basis ι K V) (f : ι → ι → K) (i j : ι) :
    coeff b (tensorOf b f) i j = f i j :=
  congrFun ((b.tensorProduct b).equivFun.apply_symm_apply
    (fun ij => f ij.1 ij.2)) (i, j)

/-- A symmetric tensor with zero diagonal is a norm. Keep exactly one
entry from each pair of transposed off-diagonal entries. -/
theorem zero_diagonal (b : Module.Basis ι K V) (x : fixed (flip K V))
    (hz : ∀ i, coeff b x.val i i = 0) : ∃ y, y + flip K V y = x.val := by
  let index := Fintype.equivFin ι
  have symm : ∀ i j, coeff b x.val j i = coeff b x.val i j := by
    intro i j
    rw [← coeff_flip, fixed_eq x]
  refine ⟨tensorOf b (fun i j => if index i < index j then coeff b x.val i j else 0), ?_⟩
  apply coeff_ext b
  intro i j
  rw [coeff_add, coeff_flip, coeff_tensorOf, coeff_tensorOf]
  rcases lt_trichotomy (index i) (index j) with h | h | h
  · rw [ite_eq_left h, ite_eq_right (not_lt_of_ge h.le), add_zero]
  · have hij := index.injective h
    subst j
    rw [ite_eq_right (lt_irrefl _), zero_add, hz]
  · rw [ite_eq_right (not_lt_of_ge h.le), ite_eq_left h, zero_add, symm]

theorem diagonal_exists (b : Module.Basis ι K V) (d : ι → K) :
    ∃ x : fixed (flip K V), ∀ i, coeff b x.val i i = d i := by
  classical
  let x := tensorOf b (fun i j => if i = j then d i else 0)
  have hx : flip K V x = x := by
    apply coeff_ext b
    intro i j
    rw [coeff_flip, coeff_tensorOf, coeff_tensorOf]
    by_cases h : i = j
    · subst j
      rfl
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
  refine ⟨⟨x, hx⟩, ?_⟩
  intro i
  change coeff b x i i = d i
  rw [coeff_tensorOf, ite_eq_left rfl]

def diagonal (b : Module.Basis ι K V) : V ⊗[K] V →ₗ[K] (ι → K) :=
  LinearMap.pi fun i => (LinearMap.proj (i,i)).comp (b.tensorProduct b).equivFun.toLinearMap

theorem diagonal_equiv [CharP K 2] (b : Module.Basis ι K V) :
    ∃ D : H (flip K V) ≃ₗ[K] (ι → K),
      ∀ x : fixed (flip K V), ∀ i, D (cls (flip K V) x) i = coeff b x.val i i := by
  have kill : ∀ a, diagonal b (a + flip K V a) = 0 := by
    intro a
    funext i
    change coeff b (a + flip K V a) i i = 0
    rw [coeff_add, coeff_flip, CharTwo.add_self_eq_zero]
  let d := descend (flip K V) (diagonal b) kill
  have hd : ∀ x : fixed (flip K V), ∀ i, d (cls (flip K V) x) i = coeff b x.val i i :=
    fun _ _ => rfl
  have hinj : Function.Injective d := by
    apply (injective_iff_map_eq_zero d).mpr
    intro z
    obtain ⟨x, rfl⟩ := cls_surjective (flip K V) z
    intro hz
    apply (cls_zero _ x).mpr
    apply zero_diagonal b
    intro i
    exact (hd x i).symm.trans (congrFun hz i)
  have hsurj : Function.Surjective d := by
    intro z
    obtain ⟨x, hx⟩ := diagonal_exists b z
    exact ⟨cls (flip K V) x, funext (fun i => (hd x i).trans (hx i))⟩
  exact ⟨LinearEquiv.ofBijective d ⟨hinj, hsurj⟩, hd⟩

theorem square_injective [CharP K 2] {x y : K} (h : x^2 = y^2) : x = y := by
  have hx : (x + y)^2 = 0 := by rw [CharTwo.add_sq, h, CharTwo.add_self_eq_zero]
  have hxy := eq_neg_iff_add_eq_zero.mpr (sq_eq_zero_iff.mp hx)
  exact hxy.trans (CharTwo.neg_eq y)

theorem tensor : tensorStatement := by
  intro K V ι _ _ _ _ _ b
  obtain ⟨D, hD⟩ := diagonal_equiv b
  let pure : V → fixed (flip K V) := fun v => ⟨v ⊗ₜ[K] v, flip_pure v v⟩
  let Q := fun v => cls (flip K V) (pure v)
  have hQ : ∀ v i, D (Q v) i = (b.repr v i)^2 := by
    intro v i
    refine (hD (pure v) i).trans ?_
    change (b.tensorProduct b).repr (v ⊗ₜ[K] v) (i, i) = _
    rw [Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, pow_two]
  refine ⟨D, Q, hD, fun v => ⟨pure v, rfl, rfl⟩, hQ, ?_, ?_, ?_, ?_, ?_⟩
  · intro v w
    apply D.injective
    funext i
    rw [map_add, Pi.add_apply, hQ, hQ, hQ, map_add, Finsupp.add_apply, CharTwo.add_sq]
  · intro c v
    apply D.injective
    funext i
    rw [map_smul, Pi.smul_apply, hQ, hQ, map_smul, Finsupp.smul_apply, smul_eq_mul,
      smul_eq_mul, mul_pow]
  · intro v w h
    apply b.equivFun.injective
    funext i
    change b.repr v i = b.repr w i
    apply square_injective
    rw [← hQ, ← hQ, h]
  · intro roots z
    obtain ⟨r, hr⟩ := Classical.axiomOfChoice (fun i => roots (D z i))
    refine ⟨b.equivFun.symm r, D.injective ?_⟩
    funext i
    rw [hQ]
    change (b.equivFun (b.equivFun.symm r) i)^2 = _
    rw [LinearEquiv.apply_symm_apply, hr]
  · intro g
    refine ⟨push (TensorProduct.map g g) (flip_map g),
      push_induces (TensorProduct.map g g) (flip_map g), ?_⟩
    intro v
    exact push_induces (TensorProduct.map g g) (flip_map g) (pure v) (pure (g v))
      (TensorProduct.map_tmul g g v v)

end
end Frontier.Tate
