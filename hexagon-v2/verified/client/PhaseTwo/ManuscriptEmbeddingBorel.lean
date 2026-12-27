import PhaseTwo.ManuscriptEmbeddingOrder

/-!
# Positive-root derivatives preserve subspaces invariant under the Borel
-/
namespace PhaseTwo.ManuscriptEmbedding
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

variable [CharP K 2] [IsAlgClosed K]

structure BStable (F : G.Flag) (X : G.AlgebraAction R) (I : Ideal R) : Prop where
  torus : ∀ t, ∀ x ∈ I, X.act (F.T.τ t) x ∈ I
  upper : ∀ g ∈ F.U, ∀ x ∈ I, X.act g x ∈ I

theorem parameter_stable {a : F.P} (r : F.Parameter a) (M : Submodule K A)
    (h : ∀ t, ∀ x ∈ M, G.regularR (r.u t) x ∈ M)
    {x : A} (hx : x ∈ M) : field G r.vector x ∈ M := by
  apply (Submodule.Quotient.mk_eq_zero M).mp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro l
  let u := l.comp M.mkQ
  let y := G.rightRegular.rep.coeff u x
  have he : r.path.eval y = 0 := by
    apply Polynomial.funext
    intro t
    rw [← Point.specializeAt_eval,r.path_at,Polynomial.eval_zero]
    change (G.pointDual (r.u t)).lin (G.rightRegular.rep.coeff u x) = 0
    rw [Representation.coeff_eval,point_action]
    change l (M.mkQ (G.regularR (r.u t) x)) = 0
    rw [show M.mkQ _ = 0 from (Submodule.Quotient.mk_eq_zero M).mpr (h t _ hx),map_zero]
  change u (G.rightRegular.rep.action r.vector.val x) = 0
  rw [←Representation.coeff_eval,r.vector_apply]
  exact he ▸ Polynomial.coeff_zero 1

theorem extraction_B (p : d.RootGroups) (M : Submodule K A)
    (ht : ∀ t, ∀ x ∈ M, G.regularR (F.T.τ t) x ∈ M)
    (hu : ∀ g ∈ F.U, ∀ x ∈ M, G.regularR g x ∈ M)
    {x : A} (hx : x ∈ M) : borel p x ∈ M := by
  have he : d.evenProject x ∈ M := by
    rw [← d.rightSplit.sum_proj x,map_sum]
    refine M.sum_mem fun a _ => ?_
    rw [d.evenProject_eig (d.right_eig a x)]
    split
    · apply d.rightSplit.proj_mem _ hx
      rintro _ ⟨t,rfl⟩
      exact ht t
    exact M.zero_mem
  have hp (l : List ↥d.roots) : p.P l (d.evenProject x) ∈ M := by
    induction l with
    | nil => exact he
    | cons i l ih =>
      exact parameter_stable (p.root _ i.property).plus M
        (fun t => hu _ ((p.root _ i.property).positive t)) ih
  exact hp _

variable [Algebra.FiniteType K A] {v z : R} {I : Ideal R}

theorem Frame.borel_prime (f : Frame p X j C v z) (red : G.Reductive)
    (hi : BStable F X I) (hp : I.IsPrime) (hv : v ∉ I) {x : R} (hx : x ∈ I) :
    sectionMap C z x ∈ I := by
  let M := I.restrictScalars K
  have h (g : G.Point K) (hg : ∀ a ∈ I, X.act g a ∈ I) :
      ∀ b ∈ M.map j.toLinearMap, G.regularR g b ∈ M.map j.toLinearMap := by
    rintro _ ⟨b,hb,rfl⟩
    exact ⟨_,hg b hb,f.chart.act g b⟩
  have he := f.borel_trace red M (extraction_B p _ (fun t => h _ (hi.torus t))
    (fun g hg => h g (hi.upper g hg)) (Submodule.mem_map_of_mem
      (show z*x ∈ M from I.mul_mem_left _ hx)))
  exact hp.mem_of_pow_mem 2 ((hp.mem_or_mem he).resolve_left hv)

end
end PhaseTwo.ManuscriptEmbedding
