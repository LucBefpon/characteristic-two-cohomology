import QuotAtlasDescent
import QuotAtlasFinite

/-! The finite triangle as locally ringed maps. The cover is tested on
all algebras and the maps of spectra and sheaves are also computed. -/
namespace QuotAtlas
open TopologicalSpace PrimeSpectrum Char2Atlas CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000

variable {K R B A E Q D : Type} [Field K] [CommRing R] [Algebra K R] [CommRing B] [Algebra K B]
    [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {U : Set R} {V : Set B} {j : R →ₐ[K] A} {i : B →ₐ[K] A} {σ : B →ₐ[K] R} {n : ℕ}

section
variable [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    [Field Q] [Algebra K Q] [Algebra B Q] [IsScalarTower K B Q] [IsFractionRing B Q]
    [Field D] [Algebra K D] [Algebra A D] [IsScalarTower K A D] [IsFractionRing A D]
    {q : RingedMap (openRings K Q V) (openRings K E U)}

theorem finite_point (h : FiniteCover (toTests q) σ n) (x : zariski U) :
    (q.pt x).val = comap σ.toRingHom x.val := by
  rw [←actual_point q]
  apply PrimeSpectrum.ext
  ext b
  apply not_iff_not.mp
  rw [←induced_unit,h.pull]
  exact coord_unit_iff x.val (σ b)

theorem finite_pull (h : FiniteCover (toTests q) σ n) (b : B) :
    q.app ⊤ (openCoord K Q V b) = openCoord K E U (σ b) := by
  apply sec_ext
  intro x
  have hv := DFunLike.congr_fun (h.pull (Sections.localTest K E x.val)) b
  exact congrArg Subtype.val ((toTests_local q x.val b).symm.trans hv)

variable [IsDomain A]

theorem transfer_triangle (G : AffineGroup K A) {hc : Covers j (charts j)}
    {hd : Covers i (charts i)}
    (m : Morphism (represented K (charts j)) (represented K (charts i)))
    (he : m.comp (parameter G hc) = parameter G hd) (h : FiniteCover m σ n) :
    ∃! q : RingedMap (openRings K Q (charts i)) (openRings K E (charts j)),
      compose q (spaceMap E D hc) = spaceMap Q D hd ∧ FiniteCover (toTests q) σ n ∧
      (∀ x, (q.pt x).val = comap σ.toRingHom x.val) ∧
      ∀ b, q.app ⊤ (openCoord K Q (charts i) b) = openCoord K E (charts j) (σ b) := by
  obtain ⟨q,rfl⟩ := toTests_surjective (E := Q) (Q := E) m
  refine ⟨q,⟨?_,h,finite_point h,finite_pull h⟩,fun q' h' => ?_⟩
  · apply group_injective G
    rw [group_comp,space_parameter,space_parameter,he]
  · apply toTests_injective
    apply Morphism.ext
    intro T _ _ p
    exact Subtype.ext ((h'.2.1.pull p).trans (h.pull p).symm)

end

variable {Y : G.AlgebraAction B} {y z : B →ₐ[K] K}

/-- Output for an upper orbit in the untwist and the ordinary lower orbit. -/
def Diagram [IsDomain A] (Y : G.AlgebraAction B) (y : B →ₐ[K] K)
    (j : R →ₐ[K] A) (n : ℕ) : Prop :=
  let i := Y.orbitAt y
  SpaceQuotient (reduced Y y) j ∧ SpaceQuotient (Y.schemeStabilizer y) i ∧
  ∃ (σ : B →ₐ[K] R) (hc : Covers j (charts j)) (hd : Covers i (charts i)),
    j.comp σ = i ∧
    ∀ (E Q D : Type) [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
      [Field Q] [Algebra K Q] [Algebra B Q] [IsScalarTower K B Q] [IsFractionRing B Q]
      [Field D] [Algebra K D] [Algebra A D] [IsScalarTower K A D] [IsFractionRing A D],
      ∃! q : RingedMap (openRings K Q (charts i)) (openRings K E (charts j)),
        compose q (spaceMap E D hc) = spaceMap Q D hd ∧ FiniteCover (toTests q) σ (2^n) ∧
        (∀ x, (q.pt x).val = comap σ.toRingHom x.val) ∧
        ∀ b, q.app ⊤ (openCoord K Q (charts i) b) = openCoord K E (charts j) (σ b)

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {C : Type} [CommRing C] [Algebra K C] {u : G.Point K}
    {f : C →ₐ[K] Y.firstInvariants} {F : G.Flag} {N : ℕ}

theorem root_diagram (red : G.Reductive) (e : z = y.comp (Y.act u⁻¹))
    (row : Y.OrbitRow z f F N) (Z : G.AlgebraAction C)
    (hf : Representation.FactorsFrobenius Z.rep)
    (he : Z.Equivariant Y (Y.firstInvariants.val.comp f))
    (hr : Module.finrank K (Y.orbitDifferential z).range + n = N) :
    letI := red.domain
    Diagram Y y (Y.orbitRoot y f red.smooth) n := by
  let := red.domain
  let := source_finite red row
  have hc := root_charts red e row Z hf he
  have hd := orbit_cover Y y red (original_injective row red.smooth e)
  have hi := spectrum_image (root_injective red.smooth e row) hc
  obtain ⟨hs,_,_,_,_,lo,hl,_,m,hm,hf'⟩ := root_finite red e row Z hf he hr
  refine ⟨to_space (root_quotient red e row Z hf he) hi,to_space (hc := hd) lo hl,
    ordinary row red.smooth,hc,hd,hs,?_⟩
  intro E Q D _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact transfer_triangle G (hd := hd) m hm hf'

#print axioms finite_point
#print axioms finite_pull
#print axioms transfer_triangle
#print axioms root_diagram

end
end QuotAtlas
