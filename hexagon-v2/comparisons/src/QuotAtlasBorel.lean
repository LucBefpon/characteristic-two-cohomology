import QuotAtlasPaired
import QuotAtlasDense
import PhaseTwo.ManuscriptOrbitJetLongest
import CharTwo.HighestStabilizers

/-! The reduced stabilizer intersected with the Borel. Taking the
radical of the final sum of ideals would give a weaker statement. -/
namespace QuotAtlas
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction CharTwo.OrbitOpen
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.Highest
open CharTwo.Extension.Integration CharTwo.Extension.FaceData
open PhaseTwo.Orbit PhaseTwo.Rep PhaseTwo.ManuscriptOrbit
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 160000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

theorem reduced_borel (red : G.Reductive) (d : F.Data) {t : G.Point K}
    {w : F.P ≃ₗ[ℤ] F.P} (ht : t^2 = 1) (hw : F.Implements t w.toLinearMap)
    (ho : OpenAt F t) :
    let Y := G.involutionAction red.smooth
    let y := involutionEval t ht
    Hull.ideal F.plus ⊔ (reduced Y y).ideal = Hull.ideal (F.plus ⊓ Y.stabilizer y) := by
  let x := psiPoint red ⟨t,ht⟩
  have hx : expPoint red x = ⟨t,ht⟩ := expPoint_psiPoint red _
  have hc : IsConj (expPoint red x).val t := by rw [hx]
  obtain ⟨J,⟨hj,hl,_⟩,_⟩ := paired_face.{0} red d x
  have hs (a : F.P) (ha : a ∈ d.roots) :=
    PhaseTwo.CReview.fixed_iff_subsystem hj hl hc ho hw ha
  obtain ⟨hp,hi⟩ := borel_scheme red hw ht ho hs
  dsimp only
  rw [reduced_ideal,central_stabilizer,sup_comm,inf_comm,hp,hi]

theorem dense_borel_ideal (red : G.Reductive) (p : d.RootGroups) (hn : p.n^2 = 1) :
    Hull.ideal F.plus ⊔ (reduced (G.involutionAction red.smooth) (involutionEval p.n hn)).ideal =
      Hull.ideal (T₀ d) := by
  let r : d.CascadeParameters := ⟨p.member⟩
  have hw : F.Implements p.n d.w₀.toLinearMap := cascade_implements red r
  have h := reduced_borel red d hn hw (open_longest red hw hn)
  exact h.trans (congrArg Hull.ideal (borel_inter_stabilizer_n red F d r hn))

theorem dense_borel_test (red : G.Reductive) (p : d.RootGroups) (hn : p.n^2 = 1)
    {S : Type} [CommRing S] [Algebra K S] (b : G.Point S) :
    b ∈ ((Hull.incl F.plus).point (R := S)).range ∧
      b ∈ (reduced (G.involutionAction red.smooth) (involutionEval p.n hn)).points S ↔
    b ∈ ((Hull.incl (T₀ d)).point (R := S)).range := by
  rw [Hull.points,Hull.points,SubgroupEquations.test]
  change Hull.ideal F.plus ≤ RingHom.ker b.eval.toRingHom ∧ _ ↔
    Hull.ideal (T₀ d) ≤ RingHom.ker b.eval.toRingHom
  rw [←dense_borel_ideal red p hn,sup_le_iff]

theorem dense_borel_coordinates (red : G.Reductive) (p : d.RootGroups) (hn : p.n^2 = 1)
    {S : Type} [CommRing S] [Algebra K S] (b : G.Point S)
    (hb : b ∈ ((Hull.incl F.plus).point (R := S)).range) :
    b.eval.comp (tateRoot red hn) = (1 : G.Point S).eval.comp (tateRoot red hn) ↔
      b ∈ ((Hull.incl (T₀ d)).point (R := S)).range := by
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  obtain ⟨_,row,_⟩ := dense_row red p
  rw [eq_comm,row_fibres red row,inv_one,one_mul,←dense_borel_test red p hn b,and_iff_right hb]

#print axioms reduced_borel
#print axioms dense_borel_ideal
#print axioms dense_borel_test
#print axioms dense_borel_coordinates

end
end QuotAtlas
