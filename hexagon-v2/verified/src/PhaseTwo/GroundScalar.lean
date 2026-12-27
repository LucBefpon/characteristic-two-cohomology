import ExtensionA204.FaceAndDoubleRees
import CharTwo.LocalScalarCone
import CharTwo.BaseAction

/-!
# Projections on the cone and field extension

The projections are needed only over the large field. Every projection
preserves the original coordinate algebra, even if the original field
is finite. Hence it commutes with coefficient retractions.
-/
namespace PhaseTwo.Ground
open CharTwo CharTwo.AffineGroup CharTwo.ExtensionA204.FaceAndDoubleRees
open MvPolynomial
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
    (L : Type) [Field L] [Algebra K L] [CharP L 2] (s : G.Smooth)

theorem scalar_monomial (m : G.Index →₀ ℕ) (c : K) :
    (G.scalarQ L s (monomial m c)).IsHomogeneous (Finsupp.degree m) := by
  have he : G.scalarQ L s (C c) = C (algebraMap K L c) :=
    (G.scalarQ_extends L s).scalar c
  rw [monomial_eq,Finsupp.prod,map_mul,he,map_prod,Finsupp.degree_apply]
  have h := IsHomogeneous.prod m.support
    (fun i => G.scalarQ L s (X i ^ m i)) (fun i => m i) (by
      intro i _
      rw [map_pow,G.scalarQ_X,(G.extendField L).linearJet_apply]
      simpa only [one_mul] using ((G.extendField L).model.linear_hom
        ((G.extendField L).jetCovector (Scalar.incl K L A (G.coordLift i)))).pow (m i))
  simpa only [zero_add] using (isHomogeneous_C _ (algebraMap K L c)).mul h

theorem cone_action [IsReduced (L ⊗[K] G.Cone)] (u : L →ₗ[K] K)
    (v : (G.extendField L).Dual) (x : G.Cone) :
    (G.scalarCone_extends L s).part u
      (((G.extendField L).coneAction (s.extendField L)).rep.action v (G.scalarCone L s x)) =
      (G.coneAction s).rep.action (G.lowerDual L u v) x := by
  apply (G.scalarCone_extends L s).part_of_coaction
  exact (G.scalarCone_extends L s).coaction_of_point _ _
    (fun _ _ _ _ _ => G.scalarCone_point L s)

theorem group_action [IsReduced (L ⊗[K] G.Involutions)] (u : L →ₗ[K] K)
    (v : (G.extendField L).Dual) (x : G.Involutions) :
    (G.scalarI_extends L).part u
      (((G.extendField L).involutionAction (s.extendField L)).rep.action v (G.scalarI L x)) =
      (G.involutionAction s).rep.action (G.lowerDual L u v) x := by
  apply (G.scalarI_extends L).part_of_coaction
  exact (G.scalarI_extends L).coaction_of_point _ _ (G.scalarI_point L s)

variable [Infinite L]

theorem rational_projection (q : ℕ) (x : G.Cone) :
    ∃ y : G.Cone, coneProj (G.extendField L) q (G.scalarCone L s x) = G.scalarCone L s y := by
  obtain ⟨p,rfl⟩ := G.polyD.restrict_surjective x
  induction p using MvPolynomial.induction_on' with
  | add a b ha hb =>
    obtain ⟨u,hu⟩ := ha
    obtain ⟨v,hv⟩ := hb
    exact ⟨u+v,by rw [map_add,map_add,map_add,hu,hv,map_add]⟩
  | monomial m c =>
    have hm : G.scalarCone L s (G.polyD.restrict (monomial m c)) ∈
        (G.extendField L).coneDegree (Finsupp.degree m) :=
      ⟨_,(mem_homogeneousSubmodule _ _).mpr (scalar_monomial L s m c),rfl⟩
    rw [coneProj_on_coneDegree _ q _ hm]
    split
    · exact ⟨_,rfl⟩
    exact ⟨0,(map_zero _).symm⟩

theorem part_projection [IsReduced (L ⊗[K] G.Cone)] (q : ℕ) (u : L →ₗ[K] K)
    (x : (G.extendField L).Cone) :
    coneProj (G.extendField L) q (G.scalarCone L s ((G.scalarCone_extends L s).part u x)) =
    G.scalarCone L s ((G.scalarCone_extends L s).part u (coneProj (G.extendField L) q x)) := by
  have hs (c : K) (a : G.Cone) :
      G.scalarCone L s (c • a) = (algebraMap K L c) • G.scalarCone L s a := by
    rw [Algebra.smul_def,map_mul,(G.scalarCone_extends L s).scalar,Algebra.smul_def]
  obtain ⟨S,he⟩ := (G.scalarCone_extends L s).expand x
  rw [← he,map_sum,map_sum,map_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨y,hy⟩ := rational_projection L s q
    ((G.scalarCone_extends L s).part ((Scalar.basis K L).coord i) x)
  rw [Scalar.Extends.part_smul,hs,map_smul,hy,map_smul,hy,Scalar.Extends.part_smul,hs]

end
end PhaseTwo.Ground
