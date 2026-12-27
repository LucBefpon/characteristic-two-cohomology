import PhaseTwo.HeightKernelReduction
import PhaseTwo.HeightKernelStage

/-! # Strictness of morphisms whose kernel has a good filtration -/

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


theorem reduce (cell : BigCell d.weights) (con : d.ContractsBoth)
    (J : GoodFiltrationSub d V S) (hx : Relative d V S m x) :
    ∃ y ∈ S, x - y ∈ d.W V m := by
  obtain ⟨n,hn⟩ := finite_stage J hx
  obtain ⟨y,hy,hxy⟩ := reduce_series cell con (stage_series J n) hn
  exact ⟨y,J.le _ hy,hxy⟩

theorem strict (cell : BigCell d.weights) (con : d.ContractsBoth) {f : M →ₗ[K] N}
    (he : ∀ (g : L.Point K) (x : M), f (V.onPoints g x) = Z.onPoints g (f x))
    (J : GoodFiltrationSub d V (LinearMap.ker f)) (m : ℤ) :
    (d.W V m).map f = LinearMap.range f ⊓ d.W Z m := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨⟨x,rfl⟩,(d.split V).level_map (d.split Z) f he hx⟩
  rintro _ ⟨⟨x,rfl⟩,hx⟩
  have h : Relative d V (LinearMap.ker f) m x := by
    intro g i hi
    rw [LinearMap.mem_ker,(d.split V).natural (d.split Z) f (fun t _ => he t),he]
    exact hx g i hi
  obtain ⟨y,hy,hxy⟩ := reduce cell con J h
  exact ⟨x-y,hxy,by rw [map_sub,LinearMap.mem_ker.mp hy,sub_zero]⟩

theorem strict_surjective [CharP K 2] [Algebra.FiniteType K A]
    (red : L.Reductive) {f : M →ₗ[K] N}
    (he : ∀ (g : L.Point K) (x : M), f (V.onPoints g x) = Z.onPoints g (f x))
    (hs : Function.Surjective f) (J : GoodFiltrationSub d V (LinearMap.ker f)) (m : ℤ) :
    (d.W V m).map f = d.W Z m := by
  let q := d.orderSectionData red
  rw [strict q.big (q.parameters.contracts q.positive) he J,LinearMap.range_eq_top.mpr hs,top_inf_eq]


end
end PhaseTwo.HeightKernel
