import PhaseTwo.HeightKernelCount

/-! # Additivity of induced multiplicities under a surjection with good kernel -/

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


variable {f : M →ₗ[K] N}
    (he : ∀ (g : L.Point K) (x : M), f (V.onPoints g x) = Z.onPoints g (f x))

include he in
theorem weight_map (hx : x ∈ d.weight V μ) : f x ∈ d.weight Z μ := by
  rw [← (d.split V).proj_same hx,(d.split V).natural (d.split Z) f (fun t _ => he t)]
  exact (d.split Z).weight_proj _ _

include he in
theorem reflect_level (hi : Function.Injective f) (m : ℤ) :
    d.W V m = (d.W Z m).comap f := by
  refine le_antisymm (fun _ hx => (d.split V).level_map (d.split Z) f he hx) ?_
  intro x hx g i h
  apply hi
  rw [(d.split V).natural (d.split Z) f (fun t _ => he t),he,map_zero]
  exact hx g i h

include he in
theorem topWeight_map (μ : F.P) (h : (d.W V (d.height μ)).map f = d.W Z (d.height μ)) :
    (topWeight d V ⊤ μ).map f = topWeight d Z ⊤ μ := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨⟨Submodule.mem_top,h.le ⟨x,hx.1.2,rfl⟩⟩,weight_map he hx.2⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := h.ge hy.1.2
  refine ⟨(d.split V).proj μ x,⟨⟨Submodule.mem_top,?_⟩,(d.split V).weight_proj _ _⟩,?_⟩
  · exact (d.split V).proj_mem (fun t _ => (d.split V).level_stable _ t) hx μ
  rw [(d.split V).natural (d.split Z) f (fun t _ => he t)]
  exact (d.split Z).proj_same hy.2

variable [CharP K 2] [Algebra.FiniteType K A]
include he

theorem multiplicity_add [Module.Finite K M] (red : L.Reductive)
    (ho : Function.Surjective f) (J : GoodFiltrationSub d V (LinearMap.ker f)) (μ : F.P) :
    multiplicity d V ⊤ μ = multiplicity d V (LinearMap.ker f) μ + multiplicity d Z ⊤ μ := by
  let P := topWeight d V ⊤ μ
  let Q := topWeight d Z ⊤ μ
  let S := topWeight d V (LinearMap.ker f) μ
  have h : P.map f = Q := topWeight_map he μ (strict_surjective red he ho J _)
  let p : P →ₗ[K] Q := (f.comp P.subtype).codRestrict Q fun x => h.le ⟨x.val,x.property,rfl⟩
  have hp : Function.Surjective p := by
    intro y
    obtain ⟨x,hx,e⟩ := h.ge y.property
    exact ⟨⟨x,hx⟩,Subtype.ext e⟩
  have hs : S ≤ P := topWeight_le le_top
  have hk : LinearMap.ker p = LinearMap.range (Submodule.inclusion hs) := by
    rw [Submodule.range_inclusion]
    apply Submodule.ext
    intro x
    constructor
    · intro hx
      have hz : f x.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
      exact ⟨⟨LinearMap.mem_ker.mpr hz,x.property.1.2⟩,x.property.2⟩
    exact fun hx => LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp hx.1.1))
  exact rank_short (Submodule.inclusion_injective hs) hk hp

theorem count_difference [Module.Finite K M] (red : L.Reductive)
    (ho : Function.Surjective f) (J : GoodFiltrationSub d V (LinearMap.ker f))
    (μ : F.P) {n : ℕ} (hn : J.stage n = LinearMap.ker f) :
    factorCount J μ n = multiplicity d V ⊤ μ - multiplicity d Z ⊤ μ := by
  rw [count_factors red J μ hn,multiplicity_add he red ho J μ,Nat.add_sub_cancel]


end
end PhaseTwo.HeightKernel
