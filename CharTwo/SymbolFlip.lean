import CharTwo.SymbolHull
import Frontier.TateTensor
import Frontier.TateBlocks

/-!
# The diagonal action on a tensor-flip Tate quotient

The verified tensor calculation identifies every Tate class with a
unique diagonal tensor over a perfect field. Consequently a vector
fixed by the upper subgroup comes from the upper-fixed line in the
original representation. Its torus character is the square of the
character of that line.
-/
namespace CharTwo.Symbol.Flip
open Frontier.Tate
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K M Γ Λ : Type} [Field K] [AddCommGroup M] [Module K M] [Group Γ]

def tensorClass (K : Type) [Field K] [Module K M] (v : M) : H (flip K M) :=
  cls (flip K M) ⟨v ⊗ₜ[K] v, flip_pure v v⟩

def move (g : M →ₗ[K] M) : H (flip K M) →ₗ[K] H (flip K M) :=
  push (TensorProduct.map g g) (flip_map g)

theorem move_tensor (g : M →ₗ[K] M) (v : M) :
    move g (tensorClass K v) = tensorClass K (g v) :=
  push_induces _ (flip_map g) _ _ (TensorProduct.map_tmul g g v v)

theorem tensor_smul (c : K) (v : M) :
    tensorClass K (c • v) = c^2 • tensorClass K v := by
  rw [tensorClass, tensorClass, ← map_smul]
  apply congrArg (cls _)
  apply Subtype.ext
  change (c • v) ⊗ₜ[K] (c • v) = c ^ 2 • (v ⊗ₜ[K] v)
  rw [TensorProduct.smul_tmul_smul, sq]

variable [CharP K 2] [Module.Finite K M]

theorem tensor_bijective (perfect : ∀ x : K, ∃ y, y^2 = x) :
    Function.Bijective (tensorClass K (M := M)) := by
  obtain ⟨_,Q,_,hp,_,_,_,hi,hs,_⟩ := tensor K M _ (Module.finBasis K M)
  have hq : Q = tensorClass K := by
    funext v
    obtain ⟨x,hx,h⟩ := hp v
    exact h.trans (congrArg (cls _) (Subtype.ext hx))
  rw [← hq]
  exact ⟨hi,hs perfect⟩

theorem rank (K M : Type) [Field K] [CharP K 2] [AddCommGroup M] [Module K M]
    [Module.Finite K M] : Module.finrank K (H (flip K M)) = Module.finrank K M := by
  obtain ⟨D,_⟩ := diagonal_equiv (Module.finBasis K M)
  rw [D.finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-- A torus eigenclass fixed by all raising operators. -/
theorem highest (perfect : ∀ x : K, ∃ y, y^2 = x)
    {W : Weights K Γ Λ} {ρ : Action K Γ M} {i j : Λ} {v : M}
    (hw : v ∈ W.eig ρ i)
    (hu : ∀ y, (∀ u ∈ W.upper, ρ u y = y) → ∃ c : K, y = c • v)
    {x : H (flip K M)} (hn : x ≠ 0)
    (hx : ∀ u ∈ W.upper, move (ρ u) x = x)
    (ht : ∀ t ∈ W.torus, move (ρ t) x = W.χ j t • x) :
    (∀ t ∈ W.torus, W.χ j t = W.χ i t ^ 2) ∧
      ∃ c : K, c ≠ 0 ∧ x = c • tensorClass K v := by
  obtain ⟨hinj,hsurj⟩ := tensor_bijective (M := M) perfect
  obtain ⟨y,rfl⟩ := hsurj x
  obtain ⟨a,rfl⟩ := hu y (fun u h => hinj ((move_tensor _ _).symm.trans (hx u h)))
  have he : tensorClass K (a • v) = a^2 • tensorClass K v := tensor_smul a v
  refine ⟨fun t h => ?_,a^2, fun ha => hn (he.trans (by rw [ha, zero_smul])),he⟩
  apply smul_left_injective K hn
  dsimp only
  rw [← ht t h, move_tensor, map_smul, (W.mem_eig _).mp hw t h, smul_comm, tensor_smul]

end
end CharTwo.Symbol.Flip
