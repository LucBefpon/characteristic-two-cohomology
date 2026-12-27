import CharTwo.VertexDirectLocal

/-!
# The zeroth Ext and local cohomology groups

In cohomological degree zero the construction gives ordinary Hom and
the homogeneous elements of R annihilated by some power of the irrelevant
ideal. Under these identifications the colimit maps are evaluation at one.
-/
namespace CharTwo.Canonical.Direct
noncomputable section
set_option autoImplicit false
variable {K R : Type} [Field K] [CharP K 2] [CommRing R] [Algebra K R]
    (U : IndexedAlgebra K R ℤ)

def zeroCycle (m : ℕ) (j : ℤ) : maps U m 0 j →ₗ[K] Z U m 0 j :=
  (d U m 0).restrict fun z hz => ⟨d_mem hz,LinearMap.mem_ker.mpr (d_d z)⟩

def zeroth (m : ℕ) (j : ℤ) : maps U m 0 j ≃ₗ[K] Piece U m 0 j :=
  LinearEquiv.ofBijective ((ofCycle U m 0 j).comp (zeroCycle U m j)) (by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro z hz
      rw [LinearMap.comp_apply,ofCycle_degree_zero_iff] at hz
      apply Subtype.ext
      apply maps_ext
      apply start_injective K R
      exact LinearMap.congr_fun (congrArg Subtype.val hz) 1 |>.trans (map_zero _).symm
    intro x
    obtain ⟨z,rfl⟩ := ofCycle_surjective U _ _ _ x
    obtain ⟨hg,hd⟩ := (mem_Z _).mp z.property
    obtain ⟨y,hy,he⟩ := homogeneous_exact U hg hd
    have hk : ∀ a ∈ (irrelevant U)^m, a • y = 0 := by
      intro a ha
      apply start_injective K R
      rw [map_smul,he,killed z.val a ha,map_zero]
    refine ⟨⟨fromValue y hk,(mem_maps _).mpr (by rwa [fromValue_one])⟩,
      congrArg (ofCycle U m 0 j) (Subtype.ext (maps_ext ?_))⟩
    change differential K R 0 (fromValue y hk 1) = z.val 1
    rw [fromValue_one,he])

abbrev sections (j : ℤ) := homogeneous U 0 j ⊓ torsion U 0

def supportedCycle (j : ℤ) : sections U j →ₗ[K] cycles U 0 j :=
  ((differential K R 0).restrictScalars K).restrict fun x hx =>
    ⟨⟨homogeneous_d U hx.1,torsion_d U hx.2⟩,square K R 0 x⟩

def sectionsEquiv (j : ℤ) : sections U j ≃ₗ[K] LocalCohomology U 0 j :=
  LinearEquiv.ofBijective ((cls U 0 j).comp (supportedCycle U j)) (by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      rw [LinearMap.comp_apply,cls_zero_iff] at hx
      obtain ⟨y,hy,he⟩ := hx
      rw [incoming_zero,Submodule.mem_bot] at hy
      rw [hy] at he
      exact Subtype.ext (start_injective K R he.symm)
    intro x
    obtain ⟨z,rfl⟩ := cls_surjective U _ _ x
    obtain ⟨⟨hg,hk⟩,hd⟩ := (mem_cycles U).mp z.property
    obtain ⟨y,hy,he⟩ := homogeneous_exact U hg hd
    obtain ⟨m,hm⟩ := hk
    refine ⟨⟨y,hy,m,fun a ha => ?_⟩,congrArg (cls U 0 j) (Subtype.ext he)⟩
    apply start_injective K R
    rw [map_smul,he,hm a ha,map_zero])

theorem inclusion_zeroth (m : ℕ) (j : ℤ) (z : maps U m 0 j) :
    inclusion U m 0 j (zeroth U m j z) =
      sectionsEquiv U j ⟨z.val 1,(mem_maps _).mp z.property,m,killed z.val⟩ := rfl

end
end CharTwo.Canonical.Direct
