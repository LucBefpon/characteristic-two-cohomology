import PhaseTwo.ManuscriptMinusculeLabels

/-!
# The base signed triple formula and its transport into Ext
-/
namespace PhaseTwo.ManuscriptMinuscule
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.Highest CharTwo.Spin
open _root_.PhaseTwo.Manuscript.Parabolic
open scoped Classical Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b μ lam ν : F.P} {x y f : A}

open CharTwo.DegreeTable
variable {ht : HasType d typeE7} (hp : Pinned p) (sc : SimplyConnected ht)

open MvPolynomial
include hp sc

theorem base_triples : tripleSum hp (sc.omega 6) = (e7cycle hp sc).val := by
  have h := e8_atamanova_luzgarev_matching.2.1
  have hΓ := selfDual sc hp.red (sc.weightEquiv_omega 6) typeE7_omega7_isSelfDualMinuscule
  have he : -ht.rootMap (alTarget (unitVec 7)) = (2 : ℤ) • sc.omega 6 := by
    rw [h.2.1,map_neg,neg_neg,← displacement sc hp (sc.weightEquiv_omega 6),sub_eq_add_neg,
      ← (d.mem_Γ _).mp hΓ,two_smul]
  rw [← eval_labels hp he,cubic_identity,h.2.2.2,signedPartPoly,e7CubicQB,partPolyQB,
    Finset.sum_image (fun _ _ _ _ h' => Finset.image_injective
      (fun _ _ h'' => (Prod.mk.inj h'').2) h'),map_sum,map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.prod_image (fun _ _ _ _ h' => (Prod.mk.inj h').2),map_prod,map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold signedEval rootVar realize
  rw [aeval_X,aeval_X,Sum.elim_inr,label_neg,signedC_pos]

theorem triple_classes :
    ∃ b : Module.Basis ↥(weylOrbit d (sc.omega 6)) K ↥(G.FirstExtq 3),
      ∀ μ, ∃ z : G.polyD.cycles, z.val = tripleSum hp μ.val ∧
        (b μ).val = G.barExt (G.cupClass z) := by
  have ex (μ : ↥(weylOrbit d (sc.omega 6))) :
      ∃ (g : G.Point K) (w : Module.End ℤ F.P), w ∈ d.reflections ∧
        F.Implements g w ∧ Permutes p g w ∧ w (sc.omega 6) = μ.val := by
    obtain ⟨w,_,hw⟩ := Finset.mem_image.mp μ.property
    obtain ⟨g,hg,h⟩ := lift hp w.property
    exact ⟨g,w,w.property,hg,h,hw⟩
  choose rep σ hh using ex
  obtain ⟨b,hb⟩ := example11_9 hp sc rep
    (fun μ => ⟨σ μ,(hh μ).1,(hh μ).2.1,(hh μ).2.2.2⟩)
  refine ⟨b,fun μ => ⟨G.cycleAction.rep.action (G.pointDual (rep μ)) (e7cycle hp sc),?_,?_⟩⟩
  · rw [G.cycle_action_val]
    rw [show G.adjoint.rep.action (G.pointDual (rep μ)) (e7cycle hp sc).val =
        G.adjoint.act (rep μ) (e7cycle hp sc).val from (G.adjoint.act_apply _ _).symm]
    rw [← base_triples hp sc,translate hp (hh μ).1 (hh μ).2.1 (hh μ).2.2.1,(hh μ).2.2.2]
  rw [hb]
  change G.extAction.act (rep μ) (cubic hp sc).val = _
  rw [G.extAction.act_apply]
  change G.extAction.rep.action (G.pointDual (rep μ))
    (G.barExt (G.cupClass (e7cycle hp sc))) = _
  rw [G.ext_action,G.cup_action_cls]

end
end PhaseTwo.ManuscriptMinuscule
