import PhaseTwo.ManuscriptLateSpOrbitRing
import PhaseTwo.ManuscriptLateRootClosure
import PhaseTwo.ManuscriptGorensteinAll

/-! # Proposition 12.1, singularities of the ordinary rank scheme

Every integral element of the orbit field has square in the coordinate
ring by the common normalization theorem. Its image on the frame family
is polynomial. Square-root closure of the bounded tableau spans recovers
it in the coordinate ring itself.
-/
namespace PhaseTwo.ManuscriptLate.Sp
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open CharTwo.ExtensionA204.ConcreteExamples
open Minors (Letter)
set_option autoImplicit false
set_option maxHeartbeats 950000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}
open Minors (gram RankRing frameMap witness Family)
open Pf (select Rect ordinary)
variable {r : ℕ}
open PhaseTwo.Orbit PhaseTwo.Multiplicity
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
attribute [local instance] finite
variable [CharP K 2] [IsAlgClosed K]
open CharTwo.Vertex CharTwo.Vertex.FRegular CharTwo.FamilyFields
open PhaseTwo.Rep PhaseTwo.Clauses
set_option synthInstance.maxHeartbeats 160000

theorem normal_at {x : Null (group K n)}
    (e : RankRing K n r ≃ₐ[K] GroupCoord (reductive K n) x) :
    IsIntegrallyClosed (GroupCoord (reductive K n) x) := by
  let B := GroupCoord (reductive K n) x
  let := group_domain (reductive K n) x
  let f := (frameMap K n r).comp e.symm.toAlgHom
  let A := Family n K
  let := f.toRingHom.toAlgebra
  let L := FractionRing B
  let E := FractionRing A
  have hf : Function.Injective f := (Minors.frame_injective K n r).comp e.symm.injective
  have he : Function.Injective (algebraMap B E) := by
    rw [IsScalarTower.algebraMap_eq B A E]
    exact (IsFractionRing.injective A E).comp hf
  let j : L →ₐ[B] E := IsFractionRing.liftAlgHom
    (show Function.Injective (Algebra.ofId B E) from he)
  apply (isIntegrallyClosed_iff L).mpr
  intro z hz
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp ((hz.map j).tower_top (A := A))
  obtain ⟨b,hb⟩ := normalization_squares (group_normalization (reductive K n) x) ⟨z,hz⟩
  have h : algebraMap B L b = z^2 := congrArg Subtype.val hb
  have hsq : y^2 ∈ (frameMap K n r).range := by
    refine ⟨e.symm b,?_⟩
    change algebraMap B A b = y^2
    apply IsFractionRing.injective A E
    rw [← IsScalarTower.algebraMap_apply,← j.commutes,h,map_pow,map_pow,hy]
  obtain ⟨a,ha⟩ := Minors.root_closed y hsq
  have h' : algebraMap B A (e a) = y := by
    change frameMap K n r (e.symm (e a)) = y
    rw [e.symm_apply_apply]
    exact ha
  refine ⟨e a,j.injective ?_⟩
  change j (algebraMap B L (e a)) = j z
  rw [j.commutes,IsScalarTower.algebraMap_apply B A E,h',hy]

theorem ordinary_singularities (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] (n r : ℕ) :
    IsIntegrallyClosed (RankRing K n r) ∧ Gorenstein (RankRing K n r) ∧
      StronglyFRegular (RankRing K n r) := by
  obtain ⟨x,_,⟨e⟩⟩ := orbit_iso K n r
  let red := reductive K n
  let := group_domain red x
  let := normal_at e
  let h := group_normalization red x
  let t := AlgEquiv.ofBijective (group_inclusion red x) ⟨h.injective,h.surjective inferInstance⟩
  let u := (e.trans t).toRingEquiv
  have hs := (SplittingDomain.of_stronglyFRegular (orbit_normal_strong red x)).of_equiv u
  let := hs.domain
  let := Algebra.FiniteType.of_surjective (Minors.proj K n r)
    (Ideal.Quotient.mkₐ_surjective K (Minors.rankIdeal K n r))
  exact ⟨IsIntegrallyClosed.of_equiv e.symm.toRingEquiv,
    gorenstein_equiv u (ManuscriptGorenstein.normalizations red x),
    StronglyFRegular.of_affine K hs.strong⟩

end
end PhaseTwo.ManuscriptLate.Sp
