import SpringerOrbitPicard
import SpringerGeometricPicard
import SpringerUniversalComparison
import PhaseTwo.DerivedCover

/-!
# Corollary 10.3 on one cover in characteristic two

Choose the cover once, before the ambient flag, its positive system or the mark.
The target `Der G` is exactly the hull used in `DerivedCover.exists_based`.
Its inclusion into G is cut out by the scheme commutator ideal. This gives
the full reduced unipotent formula on that very cover. The based torus
and the compatible flag torus agree on every test algebra.
-/

namespace EvePicard
open CharTwo CharTwo.AffineGroup CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open _root_.PhaseTwo _root_.PhaseTwo.DerivedCover _root_.PhaseTwo.ManuscriptSpringer
open _root_.PhaseTwo.Rep (OpenCell)
open _root_.PhaseTwo.ManuscriptPicard _root_.PhaseTwo.ManuscriptPicard.Labels
open _root_.PhaseTwo.ManuscriptPicard.Unipotent
open SpringerOrbitPicard SpringerAffine SpringerAssignment SpringerSchemeWeights
open scoped PhaseTwo.ManuscriptPicard.Unipotent SpringerCharacterModel
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 180000

variable {K C : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing C] [Algebra K C] [Algebra.FiniteType K C] {G : AffineGroup K C}

/-- Identify the orbit theorem's derived subgroup inside the original group.
The ideal on the right tests commutators over all coefficient algebras. -/
theorem derived_subgroup (red : G.Reductive) :
    (derIncl G).ClosedImmersion ∧
      RingHom.ker (derIncl G).pull.toRingHom = Commutator.ideal G := by
  refine ⟨Hull.onto _,?_⟩
  rw [Commutator.ideal_hull (G.separating_of_smooth red.smooth)]
  exact Ideal.ext fun _ => Ideal.Quotient.eq_zero_iff_mem

/-- A single universal cover suffices for both parts of the corollary.
The flag and root data exist. For each choice, keep the same restriction map for
all marks and all representatives of their open cells. -/
theorem corollary10_3 (red : G.Reductive) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A) (_ : Algebra.FiniteType K A)
      (Y : AffineGroup K A) (ρ : Y.Hom (Der G)) (hρ : SchemeCover ρ),
      DerivedIsogeny 2 ((derIncl G).comp ρ) ∧
      (∀ ⦃D : Type⦄ [CommRing D] [Algebra K D] [Algebra.FiniteType K D]
        ⦃Z : AffineGroup K D⦄ (π : Z.Hom (Der G)), CentralIsogeny π →
          ∃! f : Y.Hom Z, π.comp f = ρ) ∧
      (Preserves 2 (inclusion ρ hρ.isogeny.finite) ∧ ∃ (_ : IsDomain (Coord 2 G)),
        ∃! e : SheafClasses (Coord 2 G) ≃*
            (connected ρ hρ.isogeny.finite).scheme.Hom (splitTorus K 1),
          ∀ (X : LineSheaf (Coord 2 G)) χ, e (sheafClass X) = χ ↔
            Realized (pull 2 ((derIncl G).comp ρ)).toRingHom
              (Transforms 2 (inclusion ρ hρ.isogeny.finite) χ) X) ∧
      FullLines red ρ ∧ Nonempty G.Flag ∧
      ∀ H : G.Flag, Nonempty H.Data ∧ ∀ d : H.Data,
        ∃ (b : Based d ρ) (F : Y.Flag) (q : F.Data) (j : H.P →ₗ[ℤ] F.P),
          (∀ (R : Type) [CommRing R] [Algebra K R],
            (b.T.splitMap.hom R).range = (F.T.splitMap.hom R).range) ∧
          Compatible ρ d q j ∧ ∀ x : Null G,
            (∃ (y : G.Point K) (w : H.P ≃ₗ[ℤ] H.P),
              H.Implements y w.toLinearMap ∧ OpenCell H (expPoint red x).val y) ∧
            ∀ (y : G.Point K) (w : H.P ≃ₗ[ℤ] H.P),
              H.Implements y w.toLinearMap → OpenCell H (expPoint red x).val y →
                ∃! v : F.P ≃ₗ[ℤ] F.P,
                  (∀ a, j (w a) = v (j a)) ∧ OrbitLines red x ρ q v := by
  obtain ⟨H₀⟩ := flag_existence K G red
  obtain ⟨d₀⟩ := H₀.data_exists red
  obtain ⟨A,_,_,_,Y,ρ,hρ,_⟩ := exists_based red d₀
  obtain ⟨hj,he⟩ := derived_subgroup red
  have hG := ConnectedReductive.two red
  have hd := SpringerSchemeComparison.derived hj he hG hρ
  have hu := (SpringerUniversalComparison.universal_iff (π := ρ) hj he hG).mp hρ
  have hp := SpringerGeometricPicard.classified hj hd hρ.isogeny.finite
  obtain ⟨_,_,_,_,hf,_⟩ := SpringerOrbitPicard.prescribed red hρ d₀
  refine ⟨A,inferInstance,inferInstance,inferInstance,Y,ρ,hρ,hd,hu.2,hp,hf,⟨H₀⟩,
    fun H => ⟨H.data_exists red,fun d => ?_⟩⟩
  obtain ⟨b⟩ := hρ.based red d
  obtain ⟨F,q,j,h,_,hl⟩ := SpringerOrbitPicard.prescribed red hρ d
  exact ⟨b,F,q,j,fun R _ _ => h.torus_eq b.T b.maximal
    (fun y hy => (Labels.preimage red hρ b y).mp hy) R,h,hl⟩

#print axioms derived_subgroup
#print axioms EvePicard.corollary10_3
end EvePicard
