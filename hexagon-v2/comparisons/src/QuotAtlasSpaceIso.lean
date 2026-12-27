import QuotAtlasRecover
import QuotAtlasDescent

/-! Comparison of the actual locally ringed maps. For another open of
an integral affine, a universal property just against such opens suffices.
In fact it is used for maps into only two targets. -/
namespace QuotAtlas
open TopologicalSpace Char2Atlas CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A R B E Q D : Type} [Field K] [CommRing A] [Algebra K A] [IsDomain A]
    [CommRing R] [Algebra K R] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {J : G.SubgroupEquations} {U : Set R} {V : Set B}
    [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    [Field Q] [Algebra K Q] [Algebra B Q] [IsScalarTower K B Q] [IsFractionRing B Q]
    [Field D] [Algebra K D] [Algebra A D] [IsScalarTower K A D] [IsFractionRing A D]

/-- All invariant maps to opens of integral affines descend uniquely.
This property for the constructed map is already a theorem. -/
def TestsOpens (J : G.SubgroupEquations) (H : RingedMap (openRings K Q V) (Base.rings K A D)) :
    Prop :=
  Invariant J (fromGroup G H) ∧
  ∀ (R E : Type) [CommRing R] [Algebra K R] [Field E] [Algebra K E] [Algebra R E]
    [IsScalarTower K R E] [IsFractionRing R E] (U : Set R)
    (φ : RingedMap (openRings K E U) (Base.rings K A D)),
    Invariant J (fromGroup G φ) →
      ∃! g : RingedMap (openRings K E U) (openRings K Q V), compose g H = φ

theorem tests_opens {H : RingedMap (openRings K Q V) (Base.rings K A D)}
    (h : Homogeneous J (fromGroup G H)) : TestsOpens J H :=
  ⟨h.invariant,fun _ _ _ _ _ _ _ _ _ _ φ => (ringed_descent H h φ).mpr⟩

theorem compare_spaces {π : RingedMap (openRings K E U) (Base.rings K A D)}
    (h : Homogeneous J (fromGroup G π))
    {H : RingedMap (openRings K Q V) (Base.rings K A D)} (hH : TestsOpens J H) :
    Homogeneous J (fromGroup G H) ∧
    ∃! F : RingedMap (openRings K E U) (openRings K Q V),
      compose F H = π ∧ ∃ L : RingedMap (openRings K Q V) (openRings K E U),
        compose L π = H ∧ compose F L = unitMap (openRings K E U) ∧
        compose L F = unitMap (openRings K Q V) := by
  obtain ⟨F,hF,uf⟩ := hH.2 R E U π h.invariant
  obtain ⟨L,hL,_⟩ := (ringed_descent π h H).mpr hH.1
  have h₁ : compose F L = unitMap (openRings K E U) := by
    apply ((ringed_descent π h π).mpr h.invariant).unique
    · change compose F (compose L π) = π
      rw [hL,hF]
    rfl
  have h₂ : compose L F = unitMap (openRings K Q V) := by
    apply (hH.2 B Q V H hH.1).unique
    · change compose L (compose F H) = H
      rw [hF,hL]
    rfl
  have a := (group_comp G L π).symm.trans (congrArg (fromGroup G) hL)
  have b := (group_comp G F H).symm.trans (congrArg (fromGroup G) hF)
  have c := (toTests_comp L F).symm.trans ((congrArg toTests h₂).trans toTests_unit)
  exact ⟨move_homogeneous h a b c,F,⟨hF,L,hL,h₁,h₂⟩,fun F' h' => uf F' h'.1⟩

theorem global_affine_injective {H : RingedMap (openRings K Q V) (Base.rings K A D)}
    (h : Homogeneous J (fromGroup G H)) : Function.Injective (H.app ⊤) := by
  intro a b he
  obtain ⟨a,rfl⟩ := (onQuotient Q V).surjective a
  obtain ⟨b,rfl⟩ := (onQuotient Q V).surjective b
  rw [affine_pull,affine_pull] at he
  exact congrArg (onQuotient Q V) (global_injective h.cover
    ((affineSections K A D).injective he))

#print axioms tests_opens
#print axioms compare_spaces
#print axioms global_affine_injective

end
end QuotAtlas
