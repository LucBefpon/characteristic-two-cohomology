import PhaseTwo.HeightKernelDifference

/-! # Multiplicity is intrinsic under equivariant embeddings -/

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
    (hi : Function.Injective f)
include he hi

theorem reflect_weight (hx : f x ∈ d.weight Z μ) : x ∈ d.weight V μ := by
  have hh : (d.split V).proj μ x = x := by
    apply hi
    rw [(d.split V).natural (d.split Z) f (fun t _ => he t)]
    exact (d.split Z).proj_same hx
  rw [← hh]
  exact (d.split V).weight_proj μ x

theorem topWeight_image (d : F.Data) (S : Submodule K M) (μ : F.P) :
    (topWeight d V S μ).map f = topWeight d Z (S.map f) μ := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨⟨⟨x,hx.1.1,rfl⟩,(d.split V).level_map (d.split Z) f he hx.1.2⟩,weight_map he hx.2⟩
  rintro _ ⟨⟨⟨x,hx,rfl⟩,hw⟩,ht⟩
  exact ⟨x,⟨⟨hx,(reflect_level he hi (d := d) _).ge hw⟩,reflect_weight he hi ht⟩,rfl⟩

theorem multiplicity_image (d : F.Data) (S : Submodule K M) (μ : F.P) :
    multiplicity d V S μ = multiplicity d Z (S.map f) μ := by
  rw [multiplicity,multiplicity,← topWeight_image he hi]
  exact (Submodule.equivMapOfInjective f hi _).finrank_eq

omit he hi in
theorem multiplicity_subtype (sep : L.separating)
    {X : L.Representation S} (hx : X.TestMap V S.subtype) (d : F.Data) (μ : F.P) :
    multiplicity d X ⊤ μ = multiplicity d V S μ := by
  have h := (Representation.intertwines_points sep _ _ _).mp
    ((Representation.intertwines_test _ _ _).mpr hx)
  have e := multiplicity_image (V := X) (Z := V) (f := S.subtype)
    (fun g x => (h g x).symm) S.subtype_injective d ⊤ μ
  rw [Submodule.map_top,Submodule.range_subtype] at e
  exact e


end
end PhaseTwo.HeightKernel
