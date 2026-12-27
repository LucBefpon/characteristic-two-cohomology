import PhaseTwo.RepIntegral
import PhaseTwo.RepRational
import PhaseTwo.RepJetPair

/-!
# A common normalization for the paired orbit closures

The simultaneous normalization lives inside the coordinate ring of G.
The two identities with the square pullbacks specify the induced
isomorphism on geometric points.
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

theorem normalizes_stationary [Algebra.FiniteType K B] (red : G.Reductive)
    (h : Chain X x) {J : Subgroup (G.Point K)} {L : Submodule K G.lie}
    (hs : X.stabilizer x = J) (hk : (X.orbitDifferential x).ker = L) :
    ∃ i : B →ₐ[K] stationary J L, Normalizes X (stationaryAction red.smooth J L) i ∧
      ∀ b, (i b).val = X.orbitAt x b := by
  subst J L
  exact ⟨inclusion X x red.smooth,chain_normalizes red h,fun _ => rfl⟩

abbrev orbit_normal (red : G.Reductive) (x : Null G) :=
  _root_.PhaseTwo.DefectGood.model (groupAction red x) (groupPoint red x)

abbrev orbit_normal_action (red : G.Reductive) (x : Null G) :=
  modelAction (groupAction red x) (groupPoint red x) red.smooth

abbrev group_inclusion (red : G.Reductive) (x : Null G) :=
  inclusion (groupAction red x) (groupPoint red x) red.smooth

theorem group_normalization (red : G.Reductive) (x : Null G) :
    Normalizes (groupAction red x) (orbit_normal_action red x) (group_inclusion red x) := by
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  exact chain_normalizes red (restriction_and_images red x).2.2.2

theorem pull_exp_square (red : G.Reductive) (x : Null G) (b : G.Involutions) :
    pull red x (frobExpRingHom red b) = groupPull red x b ^ 2 := by
  apply G.separating_of_smooth red.smooth
  intro g
  rw [pull_apply,map_pow,groupPull_apply,frobExpRingHom_eval]
  rfl

theorem pull_psi_square (red : G.Reductive) (x : Null G) (a : G.Cone) :
    groupPull red x (frobPsiRingHom red a) = pull red x a ^ 2 :=
  (paired_pull_square red x a).symm

theorem common_orbit_normalization (red : G.Reductive) (x : Null G)
    (hf : FixesKernelAt red x) :
    ∃ i : Coord x.property →ₐ[K] orbit_normal red x,
      Normalizes (closureAction red.smooth x.property) (orbit_normal_action red x) i ∧
      (∀ b : G.Involutions, i (quotient x.property (frobExpRingHom red b)) =
        group_inclusion red x (groupRes red x b) ^ 2) ∧
      (∀ a : G.Cone, group_inclusion red x (groupRes red x (frobPsiRingHom red a)) =
        i (quotient x.property a) ^ 2) := by
  let : Algebra.FiniteType K G.Cone :=
    Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  obtain ⟨i,hi,he⟩ := normalizes_stationary red (restriction_and_images red x).2.2.1
    (stabilizer_close red x).symm ((paired_ker_iff red x).mp hf)
  have sep := G.separating_of_smooth red.smooth
  have m := cone_model red.smooth x.property
  have n := group_model red x
  have hi' (a : G.Cone) : (i (quotient x.property a)).val = pull red x a :=
    (he _).trans (compare_pull sep m.equiv m.base a)
  have hj' (b : G.Involutions) :
      (group_inclusion red x (groupRes red x b)).val = groupPull red x b :=
    compare_pull sep n.equiv n.base b
  refine ⟨i,hi,fun b => Subtype.ext ?_,fun a => Subtype.ext ?_⟩
  · rw [Subalgebra.coe_pow,hi',hj',pull_exp_square]
  rw [Subalgebra.coe_pow,hi',hj',pull_psi_square]

theorem orbit_integral_equiv (red : G.Reductive) (x : Null G)
    [IsDomain (Coord x.property)] [IsDomain (GroupCoord red x)]
    (hf : FixesKernelAt red x) :
    let B := Coord x.property
    let C := GroupCoord red x
    ∃ e : integralClosure B (FractionRing B) ≃ₐ[K] integralClosure C (FractionRing C),
      (∀ b : G.Involutions, e (algebraMap B _ (quotient x.property (frobExpRingHom red b))) =
        algebraMap C _ (groupRes red x b) ^ 2) ∧
      (∀ a : G.Cone, algebraMap C _ (groupRes red x (frobPsiRingHom red a)) =
        e (algebraMap B _ (quotient x.property a)) ^ 2) := by
  intro B C
  obtain ⟨i,hi,h1,h2⟩ := common_orbit_normalization red x hf
  obtain ⟨f,hf'⟩ := normalization_equiv hi
  obtain ⟨g,hg'⟩ := normalization_equiv (group_normalization red x)
  refine ⟨f.trans g.symm,fun b => g.injective ?_,fun a => g.injective ?_⟩
  · rw [map_pow,hg',AlgEquiv.trans_apply,AlgEquiv.apply_symm_apply,hf',h1]
  rw [map_pow,hg',AlgEquiv.trans_apply,AlgEquiv.apply_symm_apply,hf',h2]


end PhaseTwo.Rep
