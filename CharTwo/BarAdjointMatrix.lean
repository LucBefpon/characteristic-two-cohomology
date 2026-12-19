import CharTwo.BarAdjoint

/-!
# Matrix expansion of universal conjugation on distributions

The entries are regular functions on G. The equations are identities
of regular functions, so every scalar extension and every infinitesimal
test point is covered.
-/

namespace CharTwo.AffineGroup
noncomputable section
open scoped TensorProduct
open MvPolynomial

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (G : AffineGroup K A)

theorem evalAug_surjective : Function.Surjective G.evalAug := by
  let := G.finite_first
  let i : G.Aug →ₗ[K] Module.Dual K G.First := {
    toFun x := x.val.lin
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have hi : Function.Injective i := fun _ _ h => Subtype.ext ((Dual.equiv G.firstGroup).injective h)
  obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  intro L
  obtain ⟨a, ha⟩ := (Module.evalEquiv K G.First).surjective (L.comp r)
  obtain ⟨a, rfl⟩ := G.π_surjective a
  refine ⟨a, LinearMap.ext fun x => ?_⟩
  change Module.evalEquiv K G.First (G.π a) (i x) = L x
  rw [ha, LinearMap.comp_apply]
  exact congrArg L (LinearMap.congr_fun hr x)

variable {β : Type} (b : Module.Basis β K G.Aug)

/-- Lift a dual basis element to a regular function on the group. -/
def barCoord (i : β) := (G.evalAug_surjective (b.coord i)).choose

theorem evalAug_barCoord (i : β) : G.evalAug (G.barCoord b i) = b.coord i :=
  (G.evalAug_surjective _).choose_spec

def barMatrix : G.Aug →ₗ[K] β → A where
  toFun x i := G.barAdj x (G.barCoord b i)
  map_add' x y := by funext i; rw [barAdj_add]; rfl
  map_smul' c x := by funext i; rw [barAdj_smul]; rfl

theorem barMatrix_apply (x : G.Aug) (i : β) :
    G.barMatrix b x i = G.barAdj x (G.barCoord b i) := rfl

variable [Fintype β]

theorem barMatrix_expand (x : G.Aug) (a : A) :
    G.barAdj x a = ∑ j, G.barMatrix b x j * algebraMap K A (G.barLin (b j) a) := by
  apply Representation.dual_ext (K := K)
  intro u
  obtain ⟨y, hy⟩ := G.barAdj_slice u x
  rw [map_sum, hy]
  calc
    G.evalAug a y = G.evalAug a (∑ j, b.coord j y • b j) := congrArg (G.evalAug a) (b.sum_repr y).symm
    _ = _ := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm, ← Algebra.smul_def, map_smul u, barMatrix_apply, hy, evalAug_barCoord,
        map_smul, smul_eq_mul, smul_eq_mul, mul_comm, barLin_apply]

theorem barMatrix_product (x y : G.Aug) (a : A) :
    G.barAdj (x*y) a =
      ∑ i, ∑ j, G.barMatrix b x i * G.barMatrix b y j *
        algebraMap K A (G.evalAug a (b i * b j)) := by
  have hb (i j : β) : G.evalAug a (b i * b j) = pair (G.barLin (b i)) (G.barLin (b j)) (G.Δ a) := by
    rw [← barLin_apply, barLin_mul]; rfl
  simp only [hb, barAdj_mul, conv_apply]
  generalize G.Δ a = t
  induction t using TensorProduct.inductionOn with
  | add t s ht hs => simp only [map_add, ht, hs, mul_add, Finset.sum_add_distrib]
  | tmul a c =>
    rw [pair_tmul, G.barMatrix_expand b x, G.barMatrix_expand b y, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [pair_tmul, map_mul, mul_mul_mul_comm]

theorem barMatrix_preserves : Bar.Relative.PreservesProduct b (G.barMatrix b) := by
  intro x y j
  rw [barMatrix_apply, G.barMatrix_product b, G.evalAug_barCoord]

omit [Fintype β] in
theorem jet_barCoord (j : β) :
    G.linearJet (G.barCoord b j) = ∑ i, X i * C (b.coord j (G.model.v i)) := by
  rw [G.linearJet_expand, ← G.evalAug_barCoord b j]
  exact Finset.sum_congr rfl fun i _ => congrArg (X i * ·)
    (congrArg C (G.evalAug_generator _ (G.lieBasis i)).symm)

theorem jet_tensor (t : A ⊗[K] A) :
    G.linearJet.rTensor A t = ∑ i, X i ⊗ₜ[K] CharTwo.slice (G.barLin (G.model.v i)) t := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, hs, ht, TensorProduct.tmul_add, Finset.sum_add_distrib]
  | tmul a c =>
    rw [LinearMap.rTensor_tmul, G.linearJet_expand, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [slice_tmul, barLin_apply, TensorProduct.tmul_smul, mul_comm, ← Algebra.smul_def]
    exact congrArg (fun r : K => (r • (X i : G.Q)) ⊗ₜ[K] c)
      (G.evalAug_generator _ (G.lieBasis i)).symm

omit [Fintype β] in
theorem barMatrix_diagonal :
    Bar.Relative.MatrixCompatible b (G.barMatrix b) G.model.v G.adjoint.ρ := by
  intro j
  rw [← G.jet_barCoord b j, ← G.jet_coaction, G.jet_tensor]
  rfl

end
end CharTwo.AffineGroup
