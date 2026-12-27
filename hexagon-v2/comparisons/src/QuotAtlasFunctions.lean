import QuotAtlasAction

/-!
Restriction, with no separately supplied section algebra isomorphism.
The test-functor calculation uses the fppf quotient and the image inside
K[G]. The maps to the Zariski sections are the ordinary coordinate maps.
-/
namespace QuotAtlas
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction CharTwo.OrbitOpen
open Char2Atlas PrimeSpectrum
noncomputable section
set_option autoImplicit false

variable {K A B C R E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {Y : G.AlgebraAction B} {y z : B →ₐ[K] K}
    {u : G.Point K} {f : C →ₐ[K] Y.firstInvariants} {F : G.Flag} {D : ℕ}
    {X : G.AlgebraAction R} {j : R →ₐ[K] A} {h : Covers j (charts j)}

/-- The two maps into K[G] are compared there, independently of any
postulated global-section model. -/
theorem restriction_bijective (hinj : Function.Injective j)
    (hi : j.range = Y.reducedRight y)
    (m : Homogeneous (reduced Y y) (parameter G h)) :
    Function.Bijective (restrictGlobal K (charts j)) := by
  let p := parameter G h
  have hr : (pullGlobal p).range = j.range :=
    (reduced_range Y y m (reduced_ideal Y y)).trans hi.symm
  constructor
  · intro a b he
    exact hinj (congrArg (pullGlobal p) he)
  · intro v
    have hv : pullGlobal p v ∈ j.range := hr.le (show pullGlobal p v ∈ (pullGlobal p).range from ⟨v,rfl⟩)
    obtain ⟨a,ha⟩ := hv
    exact ⟨a,global_injective m.cover ha⟩

section
variable [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    {U : Set R}

theorem coordinates [IsDomain R] (hb : Function.Bijective (restrictGlobal K U)) :
    ∃ e : R ≃ₐ[K] Sections K E U, e.toAlgHom = (patch K E U).coord ∧
      ∀ a, e a = Sections.comparison E U (restrictGlobal K U a) :=
  ⟨(AlgEquiv.ofBijective _ hb).trans (Sections.comparison E U),rfl,fun _ => rfl⟩

theorem section_action {J : G.SubgroupEquations}
    (m : Homogeneous J (parameter G h)) (hj : X.Equivariant G.leftRegular j)
    (hb : Function.Bijective (restrictGlobal K (charts j)))
    (hs : (Base.action X E).Invariant ⊤ (zariski (charts j) : Set (PrimeSpectrum R)))
    (g : G.Point K) (v : global (represented K (charts j))) :
    Sections.comparison E (charts j) (translateFunction m g v) =
      (Base.action X E).pullTo g (U := zariski (charts j)) (V := zariski (charts j))
        (fun _ hp => hs g (Subgroup.mem_top _) hp) (Sections.comparison E (charts j) v) := by
  obtain ⟨r,rfl⟩ := hb.surjective v
  rw [translate_coord hj]
  exact (pull_coord hs g r).symm

end

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

theorem root_functions (red : G.Reductive) (e : z = y.comp (Y.act u⁻¹))
    (row : Y.OrbitRow z f F D) (Z : G.AlgebraAction C)
    (hf : Representation.FactorsFrobenius Z.rep)
    (he : Z.Equivariant Y (Y.firstInvariants.val.comp f)) :
    Function.Bijective (restrictGlobal K (charts (Y.orbitRoot y f red.smooth))) :=
  restriction_bijective (root_injective red.smooth e row) (root_image red.smooth e row)
    (root_quotient red e row Z hf he)

set_option maxHeartbeats 650000 in
/-- Both the test-functor and the Zariski identification, with the same
coordinates, the descended action and the original marking. -/
theorem root_coordinates (red : G.Reductive) (e : z = y.comp (Y.act u⁻¹))
    (row : Y.OrbitRow z f F D) (Z : G.AlgebraAction C)
    (hf : Representation.FactorsFrobenius Z.rep)
    (he : Z.Equivariant Y (Y.firstInvariants.val.comp f)) :
    let j := Y.orbitRoot y f red.smooth
    let m := root_quotient red e row Z hf he
    let U := charts j
    let W := zariski U
    let X := Z.untwist red.smooth hf
    letI := source_domain red row
    (∃ k : Untwist K C ≃ₐ[K] global (represented K U),
      k.toAlgHom = restrictGlobal K U ∧
      (pullGlobal (parameter G (root_charts red e row Z hf he))).comp k.toAlgHom = j ∧
      ∀ (g : G.Point K) a, translateFunction m g (k a) = k (X.act g a)) ∧
    ∀ (E : Type) [Field E] [Algebra K E] [Algebra (Untwist K C) E]
      [IsScalarTower K (Untwist K C) E] [IsFractionRing (Untwist K C) E],
      ∃ (hs : (Base.action X E).Invariant ⊤ (W : Set (PrimeSpectrum (Untwist K C))))
        (k : Untwist K C ≃ₐ[K] Sections K E U),
        k.toAlgHom = (patch K E U).coord ∧
        (∀ a, k a = Sections.comparison E U (restrictGlobal K U a)) ∧
        (∀ (g : G.Point K) a, (Base.action X E).pullTo g (U := W) (V := W)
          (fun _ hp => hs g (Subgroup.mem_top _) hp) (k a) = k (X.act g a)) ∧
        ∀ (g : G.Point K) (v : global (represented K U)),
          Sections.comparison E U (translateFunction m g v) =
            (Base.action X E).pullTo g (U := W) (V := W)
              (fun _ hp => hs g (Subgroup.mem_top _) hp) (Sections.comparison E U v) := by
  intro j m U W X
  let := source_domain red row
  let := red.domain
  let := source_finite red row
  have hj : X.Equivariant G.leftRegular j := root_equivariant red.smooth Z hf he
  have hb := root_functions red e row Z hf he
  refine ⟨⟨AlgEquiv.ofBijective _ hb,rfl,rfl,translate_coord hj m⟩,?_⟩
  intro E _ _ _ _ _
  have hs : (Base.action X E).Invariant ⊤ (W : Set (PrimeSpectrum (Untwist K C))) :=
    invariant_image hj (spectrum_image (root_injective red.smooth e row) (root_charts red e row Z hf he))
  obtain ⟨k,hk,hk'⟩ := coordinates (E := E) hb
  refine ⟨hs,k,hk,hk',fun g a => ?_,section_action m hj hb hs⟩
  rw [hk',hk']
  exact pull_coord hs g a

#print axioms root_functions
#print axioms root_coordinates

end
end QuotAtlas
