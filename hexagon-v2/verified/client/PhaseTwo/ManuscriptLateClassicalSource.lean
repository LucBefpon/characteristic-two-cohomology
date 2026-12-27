import PhaseTwo.ManuscriptGorensteinAll
import PhaseTwo.DRefineTypes
import PhaseTwo.DerivedCoverGeometric
import PhaseTwo.ManuscriptLateMetric

/-! # Corollary 12.5, simply connected source in types A and C

Identify the full involution ring with the normalization of the dense
orbit closure. Its normality and Gorensteinness then pass to the
nullcone by the actual isomorphism of Theorem D.
-/
namespace PhaseTwo.ManuscriptLate.Classical
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.OrbitAndOrdinary CharTwo.Extension.WeylInvolutions
open PhaseTwo.Rep PhaseTwo.Orbit PhaseTwo.DerivedCover PhaseTwo.ManuscriptOrdinary
open PhaseTwo.ManuscriptNormal CharTwo.Vertex CharTwo.PhaseTwo.AC
set_option autoImplicit false
set_option maxHeartbeats 940000
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

theorem group (red : G.Reductive) : Gorenstein G.Involutions := by
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨rc⟩ := d.cascadeParameters_exist red
  obtain ⟨p,_,he⟩ := rc.extend red
  obtain ⟨hn,_,o,_⟩ := DefectGood.cascade_rows red rc he
  obtain ⟨x,hx⟩ := (expEquiv red).surjective ⟨p.n,hn⟩
  change expPoint red x = _ at hx
  have hi : Function.Injective (groupRes red x) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    have h0 := (groupRes_zero red x z).mp hz
    have hbase : atE red x = involutionEval p.n hn := congrArg
      (fun t : {g : G.Point K // g^2 = 1} => involutionEval t.val t.property) hx
    rw [groupPull,hbase] at h0
    exact o.group.detects.injective (h0.trans (map_zero _).symm)
  have hj : Function.Surjective (groupRes red x) := Ideal.Quotient.mkₐ_surjective _ _
  let e := AlgEquiv.ofBijective (groupRes red x) ⟨hi,hj⟩
  have hl := (group_normalization red x).surjective
    (let := involutions red; IsIntegrallyClosed.of_equiv e.toRingEquiv)
  let u := AlgEquiv.ofBijective (ManuscriptNormal.embed red x)
    ⟨(group_normalization red x).injective.comp hi,hl.comp hj⟩
  exact gorenstein_equiv u.toRingEquiv (ManuscriptGorenstein.normalizations red x)

theorem from_iso (red : G.Reductive) (h : TypeACEtaleCover red) :
    IsIntegrallyClosed G.Cone ∧ Gorenstein G.Cone := by
  obtain ⟨e,_⟩ := iso_of_typeACEtaleCover red h
  let := involutions red
  exact ⟨IsIntegrallyClosed.of_equiv e.toRingEquiv,gorenstein_equiv e.symm.toRingEquiv (group red)⟩

theorem source (hs : Semisimple G) (hc : SimplyConnected G) (hd : TypeAC d) :
    IsIntegrallyClosed G.Cone ∧ Gorenstein G.Cone := by
  obtain ⟨e,_⟩ := CoverAscent.hull_inverse hs
  have h : SchemeCover e.hom := ⟨hs.reductive,isogeny_of_iso e,hc⟩
  apply from_iso hs.reductive
  exact (hull_iff hs.reductive).mp ⟨(DRefine.type_only hs.reductive d).mpr hd,
    A,inferInstance,inferInstance,inferInstance,G,e.hom,h,etale_of_iso e⟩

end
end PhaseTwo.ManuscriptLate.Classical
