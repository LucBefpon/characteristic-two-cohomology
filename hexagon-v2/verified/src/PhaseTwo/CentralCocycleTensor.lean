import PhaseTwo.CentralCocycleSections

/-!
# Trivial multiplicity spaces in one-cocycle vanishing
-/

noncomputable section
namespace PhaseTwo.CentralCocycle
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol Algebra.TensorProduct
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

variable {V D : Type} [AddCommGroup V] [Module K V] [AddCommGroup D] [Module K D]

omit [CharP K 2] [IsAlgClosed K] in
theorem tensor_rebuild {J : Type} [Fintype J] (m : Module.Basis J K D) (z : V ⊗[K] D) :
    ∑ j, (slice (m.coord j) (TensorProduct.comm K V D z)) ⊗ₜ[K] m j = z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,TensorProduct.add_tmul,Finset.sum_add_distrib,hx,hy]
  | tmul v a =>
    simp only [TensorProduct.comm_tmul,slice_tmul,TensorProduct.smul_tmul]
    rw [← TensorProduct.tmul_sum]
    exact congrArg (v ⊗ₜ[K] ·) (m.sum_repr a)

omit [CharP K 2] [IsAlgClosed K] in
theorem tensor_move (r : D →ₗ[K] K) (T : V →ₗ[K] V) (z : V ⊗[K] D) :
    slice r (TensorProduct.comm K V D (TensorProduct.map T LinearMap.id z)) =
      T (slice r (TensorProduct.comm K V D z)) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul v a => simp

theorem tensor_split [Module.Finite K D] (red : G.Reductive) {i : F.P} (hi : d.Dominant i)
    (b : G.Point K → d.nabla i ⊗[K] D) (hr : RegularFamily G b)
    (hh : ∀ g k, b (g*k) = b g + TensorProduct.map (inducedAct d.weights i g)
      LinearMap.id (b k)) :
    ∃ v : d.nabla i ⊗[K] D, ∀ g,
      b g = TensorProduct.map (inducedAct d.weights i g) LinearMap.id v - v := by
  let m := Module.finBasis K D
  let l (j : Fin (Module.finrank K D)) : d.nabla i ⊗[K] D →ₗ[K] d.nabla i :=
    (slice (m.coord j)).comp (TensorProduct.comm K _ D).toLinearMap
  have hs (j) := sections_split red hi _ (hr.map (l j)) (by
    intro g k
    rw [hh,map_add]
    exact congrArg (l j (b g) + ·)
      (tensor_move (m.coord j) (inducedAct d.weights i g) (b k)))
  choose v hv using hs
  refine ⟨∑ j, v j ⊗ₜ[K] m j,fun g => (tensor_rebuild m (b g)).symm.trans ?_⟩
  trans ∑ j, (inducedAct d.weights i g (v j) ⊗ₜ[K] m j - v j ⊗ₜ[K] m j)
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    change l j (b g) ⊗ₜ[K] m j = _
    rw [hv,TensorProduct.sub_tmul]
  simp only [map_sum,TensorProduct.map_tmul,LinearMap.id_apply]
  exact Finset.sum_sub_distrib (fun j => inducedAct d.weights i g (v j) ⊗ₜ[K] m j)
    (fun j => v j ⊗ₜ[K] m j)

end PhaseTwo.CentralCocycle
