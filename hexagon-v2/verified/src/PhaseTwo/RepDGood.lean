import PhaseTwo.RepDIntegral

/-!
# Theorem D(5) on the actual normalization for a chosen Borel

These statements use the canonical inclusion of the given coordinate algebra
in its integral closure inside its own fraction field. The filtration test
at a single flag suffices also for an arbitrary integral intermediate ring.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.RootWeights CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.FixedVector CharTwo.Extension.Splitting
open CharTwo.Extension.Integration

open CharTwo.AstraSprint.Orbit
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.TheoremD
open CharTwo.AffineGroup.AlgebraAction CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Orbit
open Module

variable {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {X : G.AlgebraAction B} {x : B →ₐ[K] K} {Y : G.AlgebraAction C} {y : C →ₐ[K] K}
open _root_.PhaseTwo.DefectGood

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem identity_intermediate [IsDomain B] (h : Nonempty (d.GoodFiltration X)) :
    GoodIntermediate d X := by
  refine ⟨B,inferInstance,inferInstance,X,AlgHom.id K B,
    ⟨inferInstance,Function.injective_id,?_,?_,?_⟩,h⟩
  · exact equivariant_action.mpr fun _ _ => rfl
  · exact fun b => ⟨b,1,one_ne_zero,mul_one b⟩
  intro b
  let := (AlgHom.id K B).toAlgebra
  exact isIntegral_algebraMap (R := B) (x := b)

def LiteralTests (red : G.Reductive) (d : F.Data) (X : G.AlgebraAction B)
    (Z : G.AlgebraAction (integralClosure B (FractionRing B))) (p : Prop) : Prop :=
  List.TFAE [p, Nonempty (d.GoodFiltration X) ∨ Nonempty (d.GoodFiltration Z),
    GoodIntermediate d X, Nonempty (d.GoodFiltration Z),
    ∃ J : d.GoodFiltration Z, J.Rational (G.separating_of_smooth red.smooth)]

theorem literal_tests (red : G.Reductive) (d : F.Data) {p : Prop}
    {Z : G.AlgebraAction (integralClosure B (FractionRing B))}
    (hz : Normalizes X Z (IsScalarTower.toAlgHom K B _))
    (hi : GoodIntermediate d X ↔ p) (hn : p → GoodNormalization d X) :
    LiteralTests red d X Z p := by
  let := hz.domain
  have he := literal_good_iff red d hz
  unfold LiteralTests
  tfae_have 3 ↔ 1 := hi
  tfae_have 1 → 4 := fun h => he.mp (hn h)
  tfae_have 4 → 2 := Or.inr
  tfae_have 2 → 3 := fun h => h.elim identity_intermediate
    (fun k => intermediate_of_normalization (he.mpr k))
  tfae_have 4 → 5 := fun ⟨J⟩ => ⟨J,J.rational _⟩
  tfae_have 5 → 4 := fun ⟨J,_⟩ => ⟨J⟩
  tfae_finish

theorem cone_literal_tests (red : G.Reductive) :
    ∃ Z : G.AlgebraAction (integralClosure G.Cone (FractionRing G.Cone)),
      Normalizes (G.coneAction red.smooth) Z (IsScalarTower.toAlgHom K G.Cone _) ∧
      ∀ (F : G.Flag) (d : F.Data),
        LiteralTests red d (G.coneAction red.smooth) Z (ConeOrNormHasGoodFiltration red) := by
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨rc⟩ := d.cascadeParameters_exist red
  obtain ⟨p,_,he⟩ := rc.extend red
  obtain ⟨_,_,o,_⟩ := cascade_rows red rc he
  let := o.lie.domain
  obtain ⟨Z,hz⟩ := normalizing_action (model_normalizes red o.lie)
  refine ⟨Z,hz,fun F d => literal_tests red d hz
    ((cone_intermediate_iff red d).trans (cone_good_iff_indep red).symm) ?_⟩
  intro h
  obtain ⟨R,_,_,Y,i,_,hn,hg⟩ := common_normalization red ((cone_good_iff_indep red).mp h)
  exact ⟨R,inferInstance,inferInstance,Y,i,hn.cone,⟨(hg.good F d).choose⟩⟩

theorem orbit_literal_tests (red : G.Reductive) (x : Null G) :
    ∃ Z : G.AlgebraAction (integralClosure (Coord x.property) (FractionRing (Coord x.property))),
      Normalizes (closureAction red.smooth x.property) Z (IsScalarTower.toAlgHom K _ _) ∧
      ∀ (F : G.Flag) (d : F.Data),
        LiteralTests red d (closureAction red.smooth x.property) Z (FixesKernelAt red x) := by
  let : Algebra.FiniteType K G.Cone := Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  let : Algebra.FiniteType K (Coord x.property) :=
    Algebra.FiniteType.of_surjective _ (quotient_surjective x.property)
  have h := chain_normalizes red (restriction_and_images red x).2.2.1
  let := h.domain
  obtain ⟨Z,hz⟩ := normalizing_action h
  exact ⟨Z,hz,fun _ d => literal_tests red d hz (orbit_intermediate_iff red x d)
    (kernel_implies_good red x d)⟩

end PhaseTwo.Rep
