import PhaseTwo.RepNormal

/-!
# Identification with the ordinary integral closure

The birationality map identifies the normal model with the integral
closure inside the fraction field of the original ring. In particular
every element of that integral closure has square in the original ring.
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

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem normalization_equiv [IsDomain B] {i : B →ₐ[K] C} (h : Normalizes X Y i) :
    ∃ e : integralClosure B (FractionRing B) ≃ₐ[K] C,
      ∀ b, e (algebraMap B _ b) = i b := by
  let := h.target
  let := h.normal
  let f := Degree.fieldMap i.toRingHom h.injective
  have hf : Function.Bijective f := (Degree.degree_one _ h.injective).mp
    ((Degree.degree_one_iff _ h.injective).mpr h.birational)
  let e := RingEquiv.ofBijective f hf
  let j := e.symm.toRingHom.comp (algebraMap C (FractionRing C))
  have he (b : B) : e (algebraMap B (FractionRing B) b) =
      algebraMap C (FractionRing C) (i b) := Degree.fieldMap_apply _ h.injective _
  have hj (b : B) : j (i b) = algebraMap B (FractionRing B) b := by
    apply e.injective
    exact (e.apply_symm_apply _).trans (he _).symm
  have hint : ∀ c, j c ∈ integralClosure B (FractionRing B) := by
    intro c
    obtain ⟨b,hb⟩ := h.squares c
    apply IsIntegral.of_pow (show 0 < 2 by decide)
    change i b = c ^ 2 at hb
    rw [← map_pow,← hb,hj]
    exact isIntegral_algebraMap
  let k : C →ₐ[K] integralClosure B (FractionRing B) := {
    j.codRestrict _ hint with
    commutes' := by
      intro a
      apply Subtype.ext
      change j (algebraMap K C a) = algebraMap K (FractionRing B) a
      rw [← i.commutes a,hj,← IsScalarTower.algebraMap_apply] }
  have hk : Function.Bijective k := by
    constructor
    · intro a b hab
      exact (e.symm.injective.comp (IsFractionRing.injective C (FractionRing C)))
        (congrArg Subtype.val hab)
    intro z
    have hz : IsIntegral C (f z.val) := IsIntegral.map_of_comp_eq i.toRingHom f
      (RingHom.ext fun b => (he b).symm) z.property
    obtain ⟨c,hc⟩ := IsIntegrallyClosed.isIntegral_iff.mp hz
    refine ⟨c,Subtype.ext ?_⟩
    change e.symm (algebraMap C (FractionRing C) c) = z.val
    rw [hc]
    exact e.symm_apply_apply _
  refine ⟨(AlgEquiv.ofBijective k hk).symm,fun b => ?_⟩
  apply (AlgEquiv.ofBijective k hk).injective
  rw [AlgEquiv.apply_symm_apply]
  exact Subtype.ext (hj b).symm

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem normalization_squares [IsDomain B] {i : B →ₐ[K] C} (h : Normalizes X Y i) :
    Local.Squares (algebraMap B (integralClosure B (FractionRing B))) := by
  obtain ⟨e,he⟩ := normalization_equiv h
  intro a
  obtain ⟨b,hb⟩ := h.squares (e a)
  refine ⟨b,e.injective ?_⟩
  rw [he,map_pow]
  exact hb

theorem chain_squares [Algebra.FiniteType K B] [IsDomain B] (red : G.Reductive)
    (hX : Chain X x) :
    Local.Squares (algebraMap B (integralClosure B (FractionRing B))) :=
  normalization_squares (chain_normalizes red hX)


end PhaseTwo.Rep
