import QuotAtlasSpaceIso

/-! Recover the chart, coordinate isomorphism and action on any alternate
integral open model characterized by invariant descent in the atlas. -/
namespace QuotAtlas
open TopologicalSpace Char2Atlas CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 960000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [IsDomain A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} {J : G.SubgroupEquations}
    {X : G.AlgebraAction R} {j : R →ₐ[K] A} {hc : Covers j (charts j)}

def SpaceRecover (J : G.SubgroupEquations) (X : G.AlgebraAction R) (j : R →ₐ[K] A) : Prop :=
  let U := charts j
  ∃ hc : Covers j U,
    ∀ (E D : Type) [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
      [Field D] [Algebra K D] [Algebra A D] [IsScalarTower K A D] [IsFractionRing A D],
      let π := spaceMap E D hc
      TestsOpens J π ∧
      ∀ (B Q : Type) [CommRing B] [Algebra K B] [Field Q] [Algebra K Q] [Algebra B Q]
        [IsScalarTower K B Q] [IsFractionRing B Q] (V : Set B)
        (H : RingedMap (openRings K Q V) (Base.rings K A D)), TestsOpens J H →
        ∃ m : Homogeneous J (fromGroup G H),
        ∃! F : RingedMap (openRings K E U) (openRings K Q V),
          compose F H = π ∧
          (∃ L : RingedMap (openRings K Q V) (openRings K E U),
            compose L π = H ∧ compose F L = unitMap (openRings K E U) ∧
            compose L F = unitMap (openRings K Q V)) ∧
          (∀ {S : Type} [CommRing S] [Algebra K S] (x : Test K V S) (a : G.Point S),
            ((toTests F).app (m.act a x)).val = X.point ((toTests F).app x).val a⁻¹) ∧
          ∃! e : R ≃ₐ[K] Sec (openRings K Q V) ⊤,
            (∀ r, H.app ⊤ (e r) = affineSections K A D (j r)) ∧
            ∀ r, e r = F.app ⊤ (openCoord K E U r)

theorem space_recover (h : Homogeneous J (parameter G hc)) (hj : X.Equivariant G.leftRegular j)
    (hb : Function.Bijective (restrictGlobal K (charts j))) : SpaceRecover J X j := by
  refine ⟨hc,?_⟩
  intro E D _ _ _ _ _ _ _ _ _ _ π
  have hh : Homogeneous J (fromGroup G π) := by
    dsimp only [π]
    rw [space_parameter]
    exact h
  refine ⟨tests_opens hh,?_⟩
  intro B Q _ _ _ _ _ _ _ V H hH
  obtain ⟨m,F,⟨hF,L,hL,hi,hk⟩,hu⟩ := compare_spaces hh hH
  have a := (toTests_comp F L).symm.trans ((congrArg toTests hi).trans toTests_unit)
  have b := (toTests_comp L F).symm.trans ((congrArg toTests hk).trans toTests_unit)
  let e := ((AlgEquiv.ofBijective _ hb).trans (functionsIso b a)).trans (onQuotient Q V)
  have he (r : R) : e r = F.app ⊤ (openCoord K E (charts j) r) :=
    pull_functions F (restrictGlobal K (charts j) r)
  have hπ (r : R) : H.app ⊤ (e r) = affineSections K A D (j r) := by
    rw [he]
    change (compose F H).app ⊤ (openCoord K E (charts j) r) = _
    rw [hF]
    have hr : readMap π = j := space_read hc
    rw [←DFunLike.congr_fun hr r]
    exact affine_pull π (restrictGlobal K (charts j) r)
  refine ⟨m,F,⟨hF,⟨L,hL,hi,hk⟩,?_,e,⟨hπ,he⟩,?_⟩,fun F' h' => hu F' ⟨h'.1,h'.2.1⟩⟩
  · intro S _ _ x g
    have hf : (toTests F).comp (fromGroup G H) = parameter G hc :=
      (group_comp G F H).symm.trans ((congrArg (fromGroup G) hF).trans (space_parameter G hc))
    rw [h.act_compared m hf,action_formula hj]
  intro e' h'
  exact AlgEquiv.ext fun r => global_affine_injective m ((h'.1 r).trans (hπ r).symm)

#print axioms space_recover

end
end QuotAtlas
