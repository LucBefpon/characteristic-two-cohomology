import QuotAtlasAffineFunctor

/-! The descended map is now an actual map of the atlas locally ringed
spaces. Testwise invariance uses all points of the subgroup scheme. -/
namespace QuotAtlas
open TopologicalSpace PrimeSpectrum Char2Atlas CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A R B D E Q : Type} [Field K] [CommRing R] [Algebra K R] [CommRing B] [Algebra K B]
    [CommRing A] [Algebra K A] [IsDomain A] {G : AffineGroup K A} {J : G.SubgroupEquations}
    {j : R →ₐ[K] A} {U : Set R} {V : Set B}
    [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    [Field Q] [Algebra K Q] [Algebra B Q] [IsScalarTower K B Q] [IsFractionRing B Q]
    [Field D] [Algebra K D] [Algebra A D] [IsScalarTower K A D] [IsFractionRing A D]

theorem ringed_descent (π : RingedMap (openRings K E U) (Base.rings K A D))
    (h : Homogeneous J (fromGroup G π))
    (H : RingedMap (openRings K Q V) (Base.rings K A D)) :
    (∃! F : RingedMap (openRings K Q V) (openRings K E U), compose F π = H) ↔
      Invariant J (fromGroup G H) := by
  rw [←h.descends_iff]
  constructor
  · rintro ⟨F,rfl,hu⟩
    refine ⟨toTests F,(group_comp G F π).symm,?_⟩
    intro m hm
    obtain ⟨F',rfl⟩ := toTests_surjective (E := Q) (Q := E) m
    have he := (group_injective G) ((group_comp G F' π).trans hm)
    exact congrArg toTests (hu F' he)
  rintro ⟨m,hm,hu⟩
  obtain ⟨F,rfl⟩ := toTests_surjective (E := Q) (Q := E) m
  refine ⟨F,group_injective G ((group_comp G F π).trans hm),fun F' h' => ?_⟩
  exact toTests_injective (hu (toTests F') ((group_comp G F' π).symm.trans
    (congrArg (fromGroup G) h')))

def spaceMap (E D : Type) [Field E] [Algebra K E] [Algebra R E]
    [IsScalarTower K R E] [IsFractionRing R E] [Field D] [Algebra K D] [Algebra A D]
    [IsScalarTower K A D] [IsFractionRing A D] (h : Covers j (charts j)) :
    RingedMap (openRings K E (charts j)) (Base.rings K A D) :=
  representedOpen E D (charts j) ⟨j,h⟩

theorem space_read (h : Covers j (charts j)) : readMap (spaceMap E D h) = j :=
  read_unique (represented_coords (E := E) (Q := D) (⟨j,h⟩ : Test K (charts j) A))

theorem space_parameter (G : AffineGroup K A) (h : Covers j (charts j)) :
    fromGroup G (spaceMap E D h) = parameter G h := by
  apply Morphism.ext
  intro S _ _ g
  exact Subtype.ext (congrArg (fun t => g.eval.comp t) (space_read h))

theorem space_onto (h : Covers j (charts j))
    (hi : Set.range (comap j.toRingHom) = locus (charts j)) :
    Function.Surjective (spaceMap E D h).pt := by
  intro x
  obtain ⟨p,hp⟩ := hi.symm.subset x.property
  exact ⟨p,Subtype.ext ((represented_point (E := E) (Q := D)
    (⟨j,h⟩ : Test K (charts j) A) p).trans hp)⟩

/-- The map of spaces and its universal property against all opens of
integral affine schemes represented in the atlas. -/
def SpaceQuotient (J : G.SubgroupEquations) (j : R →ₐ[K] A) : Prop :=
  ∀ (E D : Type) [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    [Field D] [Algebra K D] [Algebra A D] [IsScalarTower K A D] [IsFractionRing A D],
    ∃! π : RingedMap (openRings K E (charts j)) (Base.rings K A D),
      readMap π = j ∧ (∀ x, (π.pt x).val = comap j.toRingHom x) ∧ Function.Surjective π.pt ∧
      Homogeneous J (fromGroup G π) ∧
      (∀ r, π.app ⊤ (openCoord K E (charts j) r) = affineSections K A D (j r)) ∧
      ∀ (B Q : Type) [CommRing B] [Algebra K B] [Field Q] [Algebra K Q] [Algebra B Q]
        [IsScalarTower K B Q] [IsFractionRing B Q] (V : Set B)
        (H : RingedMap (openRings K Q V) (Base.rings K A D)),
        (∃! F : RingedMap (openRings K Q V) (openRings K E (charts j)), compose F π = H) ↔
          Invariant J (fromGroup G H)

theorem to_space {hc : Covers j (charts j)}
    (h : Homogeneous J (parameter G hc)) (hi : Set.range (comap j.toRingHom) = locus (charts j)) :
    SpaceQuotient J j := by
  intro E D _ _ _ _ _ _ _ _ _ _
  let π := spaceMap E D hc
  have hm : Homogeneous J (fromGroup G π) := by rw [space_parameter]; exact h
  have hj : readMap π = j := space_read hc
  refine ⟨π,⟨hj,represented_point (⟨j,hc⟩ : Test K (charts j) A),space_onto hc hi,
    hm,?_,fun _ _ _ _ _ _ _ _ _ _ H => ringed_descent π hm H⟩,fun π' h' => ?_⟩
  · intro r
    rw [←DFunLike.congr_fun hj r]
    exact affine_pull π (restrictGlobal K (charts j) r)
  · exact asTest_bijective.injective (Subtype.ext (h'.1.trans hj.symm))

#print axioms ringed_descent
#print axioms space_parameter
#print axioms space_onto
#print axioms to_space

end
end QuotAtlas
