import PhaseTwo.ManuscriptNormalWeights

/-!
# The involution variety on the simply connected cover

Clip the coefficients of the chosen lift between zero and the
corresponding coefficients of the target. The two coordinates on an
opposition orbit then have the prescribed sum, even at a fixed node.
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
open CharTwo.PhaseTwo.AC _root_.PhaseTwo.DerivedCover
open CharTwo.Extension.FaceData CharTwo.ExtensionA204.IntegrationDischarge

theorem weights (hs : Semisimple G) (hc : SimplyConnected G) (d : F.Data) :
    PairWeights d := by
  obtain ⟨rank,_⟩ := root_structure K G hs.reductive F d
  let q := d.orderSectionData hs.reductive
  let w := q.representative
  let o := q.opposes
  let j := opp o w.involutive
  intro a ha h
  obtain ⟨b,hb⟩ := h
  rw [sub_eq_add_neg] at hb
  have eq (i : Node d) :
      restriction d a i = restriction d b i + restriction d b (j i) := by
    rw [hb,map_add,Pi.add_apply,opposite o w]
  let u : Node d → ℤ := fun i => max 0 (min (restriction d b i) (restriction d a i))
  obtain ⟨c,hc'⟩ := (coordinates hs hc d).surjective u
  refine ⟨c,dominant_of_simple_nonneg rank.support fun k hk => ?_,?_⟩
  · change 0 ≤ restriction d c ⟨k,hk⟩
    rw [hc']
    exact le_max_left _ _
  apply (coordinates hs hc d).injective
  funext i
  rw [map_add,Pi.add_apply,opposite o w,hc']
  have hj : j (j i) = i := opp_involutive o w.involutive i
  have hji := eq (j i)
  rw [hj] at hji
  have hi : 0 ≤ restriction d a i := ha _ (node_root i)
  change restriction d a i = u (j i) + u i
  unfold u
  have := eq i
  omega

theorem simply_connected (hs : Semisimple G) (hc : SimplyConnected G) :
    IsIntegrallyClosed G.Involutions := by
  obtain ⟨F⟩ := flag_existence K G hs.reductive
  obtain ⟨d⟩ := F.data_exists hs.reductive
  exact normal_of_pair_weights hs.reductive (weights hs hc d)

end
end PhaseTwo.ManuscriptNormal
