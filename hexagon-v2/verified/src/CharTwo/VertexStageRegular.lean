import CharTwo.VertexRationalMaps

/-!
# Regular families of vectors parametrized by an affine group

Regularity here includes finite support in the vector-space factor,
even when the target is infinite dimensional. We can descend regularity
through arbitrary linear relations with single-valued output.
-/
namespace CharTwo.Canonical.Stage
noncomputable section
open AffineGroup Bar.FiniteGroup
open scoped TensorProduct
set_option autoImplicit false
variable {K A M N E : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    [AddCommGroup E] [Module K E]

def Regular (f : G.Point K → M) : Prop :=
  ∃ t : M ⊗[K] A, ∀ g : G.Point K, Bar.FiniteGroup.slice g.eval.toLinearMap t = f g

namespace Regular
variable {f f' : G.Point K → M}

theorem tensor (t : M ⊗[K] A) :
    Regular (fun g : G.Point K => Bar.FiniteGroup.slice g.eval.toLinearMap t) := ⟨t,fun _ => rfl⟩

theorem const (x : M) : Regular (fun _ : G.Point K => x) :=
  ⟨x ⊗ₜ[K] (1 : A),fun g => by rw [slice_simple,show g.eval.toLinearMap 1 = 1 from
    map_one g.eval,one_smul]⟩

theorem congr (hf : Regular f) (e : ∀ g, f g = f' g) : Regular f' := funext e ▸ hf

theorem map (hf : Regular f) (L : M →ₗ[K] N) : Regular (fun g => L (f g)) := by
  obtain ⟨t,ht⟩ := hf
  exact ⟨TensorProduct.map L LinearMap.id t,fun g => by rw [Bar.FiniteGroup.slice_map,ht]⟩

theorem inject (L : M →ₗ[K] N) (hL : Function.Injective L)
    (hf : Regular (fun g => L (f g))) : Regular f := by
  obtain ⟨T,hT⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hL)
  exact (hf.map T).congr fun g => LinearMap.congr_fun hT (f g)

theorem descend (u : E →ₗ[K] M) (v : E →ₗ[K] N)
    (e : ∀ z, u z = 0 → v z = 0) (a : G.Point K → E)
    (ha : Regular (fun g => u (a g))) : Regular (fun g => v (a g)) := by
  have hr : Regular (fun g => u.rangeRestrict (a g)) :=
    inject u.range.subtype u.range.subtype_injective ha
  obtain ⟨T,hT⟩ := u.rangeRestrict.exists_rightInverse_of_surjective
    u.range_rangeRestrict
  refine ((hr.map T).map v).congr fun g => sub_eq_zero.mp ?_
  rw [←map_sub]
  apply e
  have h := congrArg Subtype.val (LinearMap.congr_fun hT (u.rangeRestrict (a g)))
  rw [map_sub]
  exact sub_eq_zero.mpr h

theorem add (hf : Regular f) (hf' : Regular f') : Regular (fun g => f g + f' g) := by
  obtain ⟨s,hs⟩ := hf
  obtain ⟨t,ht⟩ := hf'
  exact ⟨s+t,fun g => by rw [map_add,hs,ht]⟩

theorem sum {ι : Type} (S : Finset ι) (b : G.Point K → ι → M)
    (h : ∀ i, Regular fun g => b g i) : Regular (fun g => ∑ i ∈ S, b g i) := by
  choose t ht using h
  exact ⟨∑ i ∈ S, t i,fun g => by rw [map_sum]; exact Finset.sum_congr rfl fun i _ => ht i g⟩

theorem pi {ι : Type} [Fintype ι] {b : G.Point K → ι → M}
    (h : ∀ i, Regular fun g => b g i) : Regular b := by
  classical
  refine (sum Finset.univ (fun g i => Pi.single i (b g i))
    (fun i => (h i).map (LinearMap.single K (fun _ : ι => M) i))).congr fun g => ?_
  funext i
  rw [Finset.sum_apply]
  exact Fintype.sum_pi_single i (b g)

end Regular
end
end CharTwo.Canonical.Stage
