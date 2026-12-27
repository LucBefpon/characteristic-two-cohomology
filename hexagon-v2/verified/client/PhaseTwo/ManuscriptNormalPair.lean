import PhaseTwo.ManuscriptNormalOpen
import PhaseTwo.ManuscriptNormalFromProducts

/-!
# Normality under the integral weight decomposition of Corollary 10.2

Every comparison in this argument is on the ordinary coordinate
algebra. Use the dense orbit through the longest representative
and the actual map from k[G] to the normalization.
-/
namespace PhaseTwo.ManuscriptNormal
noncomputable section
open CharTwo CharTwo.Symbol CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open _root_.PhaseTwo.Manuscript.PeterWeyl
open scoped Classical Pointwise TensorProduct DirectSum
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K A C : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {q : d.SectionData} {a b : F.P} {x y z : A} {m : ℕ}
    [AddCommGroup C] [Module K C] {V : G.Representation C} {f : A →ₗ[K] C}
    {e : C →ₗ[K] K}
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptOrdinary
open CharTwo.Extension.WeylInvolutions

theorem paired (red : G.Reductive) (h : q.parameters.RootSpaces) (x : Null G)
    (hn : (expPoint red x).val = q.representative.n) (hp : PairWeights d) :
    Paired d (orbit_normal_action red x).rep := by
  have hw : F.Implements (expPoint red x).val d.w₀.toLinearMap := by
    rw [hn]
    exact q.representative.acts
  have ho : OpenAt F (expPoint red x).val := by rw [hn];exact open_longest red h
  intro i v hv hne
  obtain ⟨hd,hi⟩ := ((at_open red d x hw ho).support i).mp ⟨v,hne,hv⟩
  exact hp i hd hi

theorem normal_of_pair_weights (red : G.Reductive) (hp : PairWeights d) :
    IsIntegrallyClosed G.Involutions := by
  let := red.domain
  obtain ⟨rank,hr⟩ := root_structure K G red F d
  obtain ⟨rc⟩ := d.cascadeParameters_exist red
  obtain ⟨p,hs,he⟩ := rc.extend red
  obtain ⟨hn,_,o,_⟩ := DefectGood.cascade_rows red rc he
  let q := hs.sectionData rank.central (d.orderSectionData red).sections
  have h : q.parameters.RootSpaces := hs
  obtain ⟨x,hx⟩ := (expEquiv red).surjective ⟨p.n,hn⟩
  change expPoint red x = _ at hx
  have hx' : (expPoint red x).val = q.representative.n := congrArg Subtype.val hx
  have hu := (comparison red h x hx').onto red h hr rank.central (paired red h x hx' hp)
  have hi : Function.Injective (groupRes red x) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    have h0 := (groupRes_zero red x z).mp hz
    have hbase : atE red x = involutionEval p.n hn := congrArg
      (fun n : {g : G.Point K // g^2 = 1} => involutionEval n.val n.property) hx
    rw [groupPull,hbase] at h0
    exact o.group.detects.injective (h0.trans (map_zero _).symm)
  have hi' : Function.Injective (embed red x) := (group_normalization red x).injective.comp hi
  have hsurj : Function.Surjective (embed red x) := by
    intro v
    obtain ⟨a,ha⟩ := hu v
    exact ⟨Inversion.restrict G.σ a,ha⟩
  let := (group_normalization red x).normal
  let := (group_normalization red x).target
  exact IsIntegrallyClosed.of_equiv (AlgEquiv.ofBijective (embed red x) ⟨hi',hsurj⟩).symm.toRingEquiv

end
end PhaseTwo.ManuscriptNormal
