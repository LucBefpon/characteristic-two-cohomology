import PhaseTwo.HeightIsogenyWeight

/-! # Height preservation and reflection along a central isogeny -/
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
variable {M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {V : G.Representation M} {W : H.Representation N} {f : M →ₗ[K] N}
  (hf : ∀ (g : H.Point K) (x : M), W.onPoints g (f x) = f (V.onPoints (π.point g) x))

include hf

theorem level {m : ℤ} {x : M} (hx : x ∈ u.W V m) : f x ∈ d.W W m := by
  intro g a ha
  rw [hf]
  by_cases hr : a ∈ Set.range (hπ.characterPull redH redG F)
  · obtain ⟨b,rfl⟩ := hr
    change m < d.height (hπ.characterPull redH redG F b) at ha
    rw [height_pull redH redG hπ d u] at ha
    rw [projection redH redG hπ d u hf,hx _ b ha,map_zero]
  exact outside redH redG hπ d u hf _ hr _

theorem level_iff (hi : Function.Injective f) (m : ℤ) (x : M) :
    f x ∈ d.W W m ↔ x ∈ u.W V m := by
  refine ⟨?_,level redH redG hπ d u hf⟩
  intro hx g a ha
  obtain ⟨g,rfl⟩ := hπ.point_surjective g
  apply hi
  rw [map_zero,← projection redH redG hπ d u hf,← hf]
  exact hx g _ (show m < d.height (hπ.characterPull redH redG F a) by
    rw [height_pull redH redG hπ d u]
    exact ha)

end
end PhaseTwo.HeightIsogeny
