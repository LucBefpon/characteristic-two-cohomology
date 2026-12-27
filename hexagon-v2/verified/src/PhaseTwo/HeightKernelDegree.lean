import PhaseTwo.HeightKernelSystem
import PhaseTwo.HeightKernelEmbedding
import PhaseTwo.ABDegreeExact

/-! # Strictness, purity and multiplicity in every homogeneous geometric kernel -/

namespace PhaseTwo.HeightKernel
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Symbol CharTwo.AffineGroup.Flag.Data
open CharTwo.ExtensionA204.OrbitAndOrdinary
open LeviCheck _root_.PhaseTwo.ABDegree
set_option autoImplicit false
set_option maxHeartbeats 720000
variable {K A M N : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {L : AffineGroup K A} {F : L.Flag} {d : F.Data}
    {V : L.Representation M} {Z : L.Representation N}
    {P Q S T U : Submodule K M} {α μ : F.P} {m : ℤ} {x y : M}
variable [CharP K 2] [Algebra.FiniteType K A] {D : Submodule K N} {f : S →ₗ[K] D}


/-- The degree summands have their actual representations, with the height
filtration inherited from the ambient algebra. The last formula counts
the proper sections of every good filtration of the restriction kernel. -/
structure DegreeRestriction (red : L.Reductive) (d : F.Data)
    (V : L.Representation M) (Z : L.Representation N)
    {S : Submodule K M} {D : Submodule K N} (f : S →ₗ[K] D) where
  source : L.Representation S
  target : L.Representation D
  source_map : source.TestMap V S.subtype
  target_map : target.TestMap Z D.subtype
  restriction : source.TestMap target f
  source_good : FiniteGood d source ⊤ (L.separating_of_smooth red.smooth)
  target_good : FiniteGood d target ⊤ (L.separating_of_smooth red.smooth)
  kernel_good : FiniteGood d source (LinearMap.ker f) (L.separating_of_smooth red.smooth)
  onto : Function.Surjective f
  source_level : ∀ m, d.W source m = (d.W V m).comap S.subtype
  target_level : ∀ m, d.W target m = (d.W Z m).comap D.subtype
  strict : ∀ m, (d.W source m).map f = d.W target m
  good : ∀ m, GoodAt red d source (LinearMap.ker f ⊓ d.W source (m-1))
    (LinearMap.ker f ⊓ d.W source m) m
  rank : ∀ μ, multiplicity d V S μ =
    multiplicity d source (LinearMap.ker f) μ + multiplicity d Z D μ
  count : ∀ μ (J : GoodFiltrationSub d source (LinearMap.ker f)) (n : ℕ),
    J.stage n = LinearMap.ker f →
      factorCount J μ n + multiplicity d Z D μ = multiplicity d V S μ

theorem degree_restriction (red : L.Reductive) [Module.Finite K S]
    (h : FiniteRestriction d (L.separating_of_smooth red.smooth) V Z f) :
    Nonempty (DegreeRestriction red d V Z f) := by
  let sep := L.separating_of_smooth red.smooth
  obtain ⟨ho,X,Y,hx,hy,hf,hs,ht,J,hj,hi,n,hn,_⟩ := h
  have he := (Representation.intertwines_points sep X Y f).mp
    ((Representation.intertwines_test _ _ _).mpr hf)
  have ex := (Representation.intertwines_points sep X V S.subtype).mp
    ((Representation.intertwines_test _ _ _).mpr hx)
  have ey := (Representation.intertwines_points sep Y Z D.subtype).mp
    ((Representation.intertwines_test _ _ _).mpr hy)
  have a (μ) : multiplicity d V S μ =
      multiplicity d X (LinearMap.ker f) μ + multiplicity d Z D μ := by
    rw [← multiplicity_subtype sep hx,← multiplicity_subtype sep hy]
    exact multiplicity_add (fun g x => (he g x).symm) red ho J μ
  refine ⟨⟨X,Y,hx,hy,hf,hs,ht,⟨J,hj,hi,n,hn⟩,ho,?_,?_,?_,?_,a,?_⟩⟩
  · exact reflect_level (fun g x => (ex g x).symm) S.subtype_injective
  · exact reflect_level (fun g x => (ey g x).symm) D.subtype_injective
  · exact strict_surjective red (fun g x => (he g x).symm) ho J
  · exact fun m => at_level red J m rfl rfl
  intro μ I k hk
  rw [count_factors red I μ hk,a]


end
end PhaseTwo.HeightKernel
