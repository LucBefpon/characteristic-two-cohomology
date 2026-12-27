import PhaseTwo.ManuscriptPicardDepthAvoidance
import CharTwo.LocalAffineDimension

/-!
# Independent directions transverse to a Noether normalization

Choose directions in the kernel of a given family of linear forms,
and a coordinate for each direction. Only finite dimensional linear
algebra is needed.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000

namespace Depth

open CharTwo Module

variable {K ι σ : Type} [Field K] [Fintype ι] [Fintype σ] {n : ℕ}

def directions (w : σ → ι → K) : (ι → K) →ₗ[K] (σ → K) where
  toFun v i := w i ⬝ᵥ v
  map_add' v v' := funext (fun i => dotProduct_add (w i) v v')
  map_smul' c v := funext (fun i => dotProduct_smul c (w i) v)

theorem coefficients (l : (ι → K) →ₗ[K] K) : ∃ u : ι → K, ∀ v, u ⬝ᵥ v = l v := by
  refine ⟨fun i => l (Pi.single i 1),fun v => ?_⟩
  have hv : (∑ i, v i • Pi.single i (1:K)) = v := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  have he := congrArg l hv
  rw [map_sum] at he
  simpa [dotProduct,mul_comm] using he

theorem transverse (w : σ → ι → K) (hn : n + Fintype.card σ ≤ Fintype.card ι) :
    ∃ u v : Fin n → ι → K, (∀ i j, w i ⬝ᵥ v j = 0) ∧
      ∀ i j, u i ⬝ᵥ v j = if i = j then 1 else 0 := by
  let f := directions w
  let U := LinearMap.ker f
  have hU : n ≤ finrank K U := by
    have hd := f.finrank_range_add_finrank_ker
    have hf := Submodule.finrank_le f.range
    rw [finrank_pi] at hd hf
    unfold U
    omega
  let b := finBasis K U
  let e := Fin.castLE hU
  obtain ⟨g,hg⟩ := U.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr U.subtype_injective)
  have hg' (x : U) : g x.val = x := DFunLike.congr_fun hg x
  choose u hu using fun i => coefficients ((b.coord (e i)).comp g)
  refine ⟨u,fun i => (b (e i)).val,?_,?_⟩
  · intro i j
    exact congrFun (LinearMap.mem_ker.mp (b (e j)).property) i
  intro i j
  rw [hu,LinearMap.comp_apply,hg',Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]
  simp [e,(Fin.castLE_injective hU).eq_iff,eq_comm]

end Depth

end PhaseTwo.ManuscriptPicard.Unipotent
