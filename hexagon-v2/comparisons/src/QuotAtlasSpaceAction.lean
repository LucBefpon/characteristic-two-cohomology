import QuotAtlasCoaction
import QuotAtlasImmersion

/-! The coaction in the locally ringed model and on its full section
algebras. The identity and multiplication laws refer to all test rings. -/
namespace QuotAtlas
open TopologicalSpace PrimeSpectrum Char2Atlas CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K R A : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {j : R →ₐ[K] A} {X : G.AlgebraAction R}
    {J : G.SubgroupEquations} {hc : Covers j (charts j)}

/-- Output. The apparent inverse in the formula for g is the actual
conversion between geometric left action and the right point convention. -/
def SpaceAction (J : G.SubgroupEquations) (X : G.AlgebraAction R) (j : R →ₐ[K] A) : Prop :=
  let U := charts j
  let V := overGroup G U
  IsDomain (R ⊗[K] A) ∧
  comap X.ρ.toRingHom ⁻¹' locus U = locus V ∧
  ∃ (h : Covers j U) (m : Homogeneous J (parameter G h)),
    ∀ (E Q : Type) [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
      [Field Q] [Algebra K Q] [Algebra (R ⊗[K] A) Q]
      [IsScalarTower K (R ⊗[K] A) Q] [IsFractionRing (R ⊗[K] A) Q],
      ∃ (e : R ≃ₐ[K] Sec (openRings K E U) ⊤)
        (t : R ⊗[K] A ≃ₐ[K] Sec (openRings K Q V) ⊤),
        e.toAlgHom = openCoord K E U ∧ t.toAlgHom = openCoord K Q V ∧
        ∃! F : RingedMap (openRings K E U) (openRings K Q V),
          toTests F = rightAction m ∧ (∀ r, F.app ⊤ (e r) = t (X.ρ r)) ∧
          (∀ x, (F.pt x).val = comap X.ρ.toRingHom x.val) ∧
          ∀ {S : Type} [CommRing S] [Algebra K S] (p : Test K U S) (g a : G.Point S),
            let move := fun p g => (toTests F).app (pack p g)
            move p g = m.act g⁻¹ p ∧ (move p g).val = X.point p.val g ∧
            move p 1 = p ∧ move p (g * a) = move (move p g) a

theorem space_action (sep : G.separating) [IsDomain (R ⊗[K] A)]
    (hi : Function.Injective j) (m : Homogeneous J (parameter G hc))
    (hj : X.Equivariant G.leftRegular j) (hb : Function.Bijective (restrictGlobal K (charts j))) :
    SpaceAction J X j := by
  let U := charts j
  let V := overGroup G U
  have ht := product_functions sep hi m hb
  refine ⟨inferInstance,action_preimage m hj,hc,m,?_⟩
  intro E Q _ _ _ _ _ _ _ _ _ _
  let e := (AlgEquiv.ofBijective _ hb).trans (onQuotient E U)
  let t := (AlgEquiv.ofBijective _ ht).trans (onQuotient Q V)
  obtain ⟨F,hF⟩ := toTests_surjective (E := E) (Q := Q) (rightAction m)
  refine ⟨e,t,rfl,rfl,F,⟨hF,?_,?_,?_⟩,fun H hH =>
    toTests_injective (hH.1.trans hF.symm)⟩
  · intro r
    have he := pull_functions F (restrictGlobal K U r)
    rw [hF,action_coordinates m hj] at he
    exact he.symm
  · intro x
    rw [←actual_point F,hF]
    apply PrimeSpectrum.ext
    ext r
    apply not_iff_not.mp
    rw [←induced_unit,action_test m hj]
    exact coord_unit_iff x.val (X.ρ r)
  · intro S _ _ p g a
    rw [hF]
    dsimp only
    simp only [rightAction_pair,action_formula hj,inv_inv,inv_one,m.act_one,
      mul_inv_rev,m.act_mul,and_self]

variable {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {Y : G.AlgebraAction B} {y z : B →ₐ[K] K} {u : G.Point K}
    {f : C →ₐ[K] Y.firstInvariants} {F : G.Flag} {n N : ℕ}

def SpaceConclusion [IsDomain A] (Y : G.AlgebraAction B) (y : B →ₐ[K] K)
    (X : G.AlgebraAction R) (j : R →ₐ[K] A) (n : ℕ) : Prop :=
  OpenGeometry K (charts j) ∧ Diagram Y y j n ∧ SpaceAction (reduced Y y) X j

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

theorem root_space (red : G.Reductive) (e : z = y.comp (Y.act u⁻¹))
    (row : Y.OrbitRow z f F N) (Z : G.AlgebraAction C)
    (hf : Representation.FactorsFrobenius Z.rep)
    (he : Z.Equivariant Y (Y.firstInvariants.val.comp f))
    (hr : Module.finrank K (Y.orbitDifferential z).range + n = N) :
    letI := red.domain
    SpaceConclusion Y y (Z.untwist red.smooth hf) (Y.orbitRoot y f red.smooth) n := by
  let := red.domain
  let := source_finite red row
  let := source_domain red row
  let := source_normal red row
  let := product_domain (R := Untwist K C) red
  have hc := root_charts red e row Z hf he
  have hi := root_injective red.smooth e row
  exact ⟨open_geometry (spectrum_image hi hc),root_diagram red e row Z hf he hr,
    space_action (G.separating_of_smooth red.smooth) hi (root_quotient red e row Z hf he)
      (root_equivariant red.smooth Z hf he) (root_functions red e row Z hf he)⟩

#print axioms space_action
#print axioms root_space

end
end QuotAtlas
