import PhaseTwo.ManuscriptNormalDerived
import PhaseTwo.ABDegreeFinite
import PhaseTwo.ManuscriptEarlyHullSurjection

/-!
# Highest weights and goodness of the actual involution variety

Use the open label and the normality theorem to identify the coordinate
ring with the stationary functions. Work with rational algebra maps in
both directions of this identification.
-/
namespace PhaseTwo.ManuscriptIdeal
noncomputable section
open CharTwo CharTwo.Symbol CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.OrbitAndOrdinary CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.ManuscriptOrdinary
open _root_.PhaseTwo.ManuscriptNormal
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C} {i : B →ₐ[K] C}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {a b : F.P}

open PhaseTwo.Manuscript

theorem on_points (hi : X.Equivariant Y i) :
    Manuscript.Hull.Equivariant X.rep Y.rep i.toLinearMap := by
  intro g a
  rw [act_rep,act_rep]
  exact (Equivariant.on_act hi g a).symm

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem good_transfer (red : G.Reductive) {e : B ≃ₐ[K] C} (he : RationalIso X Y e)
    (J : d.GoodFiltration Y) : Nonempty (GoodFiltrationSub d X.rep ⊤) := by
  obtain ⟨Q⟩ := ABDegree.algebra_sub J
  have hv := on_points he.backward
  suffices Manuscript.Hull.HighestSurjective d Y.rep X.rep e.symm.toAlgHom.toLinearMap from
    (Manuscript.Hull.lemma3_1_highest hv red this Q).2.2.1
  intro a x hx
  refine ⟨e x,?_,e.symm_apply_apply x⟩
  exact (Manuscript.Hull.highestMap (on_points he.forward) d a ⟨x,hx⟩).property

theorem top (red : G.Reductive) (d : F.Data) :
    ManuscriptOrdinary.Weights (G.involutionAction red.smooth) d d.w₀ ∧
    Nonempty (GoodFiltrationSub d (G.involutionAction red.smooth).rep ⊤) := by
  let := red.domain
  obtain ⟨rank,_⟩ := root_structure K G red F d
  obtain ⟨rc⟩ := d.cascadeParameters_exist red
  obtain ⟨p,hs,he⟩ := rc.extend red
  obtain ⟨hn,_,o,_⟩ := DefectGood.cascade_rows red rc he
  let q := hs.sectionData rank.central (d.orderSectionData red).sections
  have h : q.parameters.RootSpaces := hs
  obtain ⟨x,hx⟩ := (expEquiv red).surjective ⟨p.n,hn⟩
  change expPoint red x = _ at hx
  have hx' : (expPoint red x).val = q.representative.n := congrArg Subtype.val hx
  have hw : F.Implements (expPoint red x).val d.w₀.toLinearMap := by
    rw [hx']
    exact q.representative.acts
  have ho : OpenAt F (expPoint red x).val := by rw [hx']; exact open_longest red h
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
  have hu : RationalIso (G.involutionAction red.smooth) (orbit_normal_action red x) u :=
    rationalIso_of_equivariant (equiv red x)
  exact ⟨ManuscriptOrdinary.transport hu (at_open red d x hw ho),
    good_transfer red hu (orbit_normal_good red x d).choose⟩

end
end PhaseTwo.ManuscriptIdeal
