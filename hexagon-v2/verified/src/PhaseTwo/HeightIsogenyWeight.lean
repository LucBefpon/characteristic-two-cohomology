import CharTwo.CentralRoots
import PhaseTwo.HeightLeviScalar

/-! # Height and degree along the injective character map of a central isogeny -/
namespace PhaseTwo.HeightIsogeny
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice HeightField
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [Algebra.FiniteType K A] [Algebra.FiniteType K B] {H : AffineGroup K A} {G : AffineGroup K B}
  {π : H.Hom G}
variable [IsAlgClosed K] (redH : H.Reductive) (redG : G.Reductive) (hπ : CentralIsogeny π)
  {F : H.Flag} (d : F.Data) (u : (hπ.pushFlag redH redG F).Data)

theorem height_pull (a : (hπ.pushFlag redH redG F).P) :
    d.height (hπ.characterPull redH redG F a) = u.height a := by
  rw [d.height_sum,u.height_sum,← hπ.roots_image_eq redH redG d u,
    Finset.sum_image (hπ.characterPull_injective redH redG F).injOn]
  exact Finset.sum_congr rfl fun _ hb =>
    (hπ.pair_push redH redG d u hb (hπ.root_pull redH redG d u hb) a).symm

theorem degree_pull (a : (hπ.pushFlag redH redG F).P) :
    d.degree (hπ.characterPull redH redG F a) = u.degree a := by
  rw [d.degree_sum,u.degree_sum,← hπ.cascade_image_eq redH redG d u,
    Finset.sum_image (hπ.characterPull_injective redH redG F).injOn]
  apply Finset.sum_congr rfl
  intro b hb
  have hr := u.recursion.subset hb
  exact (hπ.pair_push redH redG d u hr (hπ.root_pull redH redG d u hr) a).symm

variable {M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {V : G.Representation M} {W : H.Representation N} {f : M →ₗ[K] N}
  (hf : ∀ (g : H.Point K) (x : M), W.onPoints g (f x) = f (V.onPoints (π.point g) x))

include hf

theorem weight {a : (hπ.pushFlag redH redG F).P} {x : M} (hx : x ∈ u.weight V a) :
    f x ∈ d.weight W (hπ.characterPull redH redG F a) := by
  apply (d.eig_iff W).mpr
  intro t
  rw [hf,hπ.characterPull_spec redH redG F,(u.eig_iff V).mp hx,character_pull,map_smul]

theorem projection (a : (hπ.pushFlag redH redG F).P) (x : M) :
    (d.split W).proj (hπ.characterPull redH redG F a) (f x) = f ((u.split V).proj a x) := by
  rw [← (u.split V).sum_proj x,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro b _
  have hx := (u.split V).weight_proj b x
  have hy := weight redH redG hπ d u hf hx
  by_cases e : a = b
  · subst b
    rw [(d.split W).proj_same hy,(u.split V).proj_same hx]
  rw [(d.split W).proj_other (fun h => e (hπ.characterPull_injective redH redG F h)) hy,
    (u.split V).proj_other e hx,map_zero]

include u in
theorem outside (a : F.P) (ha : a ∉ Set.range (hπ.characterPull redH redG F)) (x : M) :
    (d.split W).proj a (f x) = 0 := by
  rw [← (u.split V).sum_proj x,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro b _
  exact (d.split W).proj_other (fun e => ha ⟨b,e.symm⟩)
    (weight redH redG hπ d u hf ((u.split V).weight_proj b x))

end
end PhaseTwo.HeightIsogeny
