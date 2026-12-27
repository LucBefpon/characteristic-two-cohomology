import PhaseTwo.DLineField
import PhaseTwo.DRationalField

/-!
# Representability of the family on perfect fields

A single morphism that integrates all lines is automatically the unique
isomorphism realizing the pairing. Equivariance is part of the integration
test on fields. The conclusion is equivariance on arbitrary test algebras.
-/
namespace PhaseTwo.LineFamily
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Extension.TangentAndRees
open SquarePair
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} (red : G.Reductive)

def byMap (f : G.Involutions →ₐ[K] G.Cone) : Family G :=
  fun _ _ _ _ _ x => x.comp f

theorem natural_byMap (f : G.Involutions →ₐ[K] G.Cone) : Natural (byMap f) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl

theorem byMap_iff (f : G.Involutions →ₐ[K] G.Cone) :
    byMap f = canonical red ↔ Paired red (AlgHom.id K G.Cone) f := by
  constructor
  · intro h
    let L := AlgebraicClosure K
    obtain ⟨hc,hi⟩ := Geometric.reductions (R := L) red
    apply (geometric_iff red L f).mpr
    intro z b
    let p := (G.scalarCone_extends L red.smooth).point (coneEval z.val z.property)
    have hp : Paired red p (p.comp f) := by
      change Paired red p (byMap f L p)
      rw [h]
      exact paired red p
    exact DFunLike.congr_fun ((paired_geometric red L z).right hp) b
  intro h
  funext L _ _ _ _ x
  exact (Paired.right (h.map x) (paired red x))

theorem integrates_byMap (f : G.Involutions →ₐ[K] G.Cone) :
    Integrates red (byMap f) ↔ Paired red (AlgHom.id K G.Cone) f := by
  rw [← byMap_iff]
  exact ⟨unique red _ (natural_byMap f),fun h => by rw [h]; exact canonical_integrates red⟩

theorem extends_to_iso {f : G.Involutions →ₐ[K] G.Cone} (hf : Integrates red (byMap f)) :
    ∃! e : G.Involutions ≃ₐ[K] G.Cone,
      e.toAlgHom = f ∧ Ground.GeometricIntegration red (AlgebraicClosure K) e := by
  have hp := (integrates_byMap red f).mp hf
  have ha : DerivedCover.Absolute red :=
    (all_forward_iff red).mp (fun _ _ _ _ x =>
      ⟨x.comp f,hp.map x,fun _ h => h.right (hp.map x)⟩)
  obtain ⟨e,he,hu⟩ := pair_iso red ha
  let := (domains red).1
  exact ⟨e,⟨he.right hp,(integration_iff red _).mpr he⟩,
    fun e' h' => hu e' ((integration_iff red _).mp h'.2)⟩

theorem representable :
    (∃ f : G.Involutions →ₐ[K] G.Cone, Integrates red (byMap f)) ↔ DerivedCover.Absolute red := by
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨e,⟨_,he⟩,_⟩ := extends_to_iso red hf
    exact ((theoremD_scheme_field red).out 2 1).mp
      (show CharTwo.ExtensionA204.ChowObstruction.AbstractVarietyIso K G from ⟨e⟩)
  intro ha
  obtain ⟨e,he,_⟩ := pair_iso red ha
  exact ⟨_,(integrates_byMap red _).mpr he⟩

theorem represented (u : Family G) (hn : Natural u) (hu : Integrates red u) :
    (∃! e : G.Involutions ≃ₐ[K] G.Cone, byMap e.toAlgHom = u) ↔ DerivedCover.Absolute red := by
  rw [unique red u hn hu]
  simp only [byMap_iff]
  exact (theoremD_rational_field red).out 5 1

end
end PhaseTwo.LineFamily
