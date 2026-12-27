import PhaseTwo.ManuscriptEarlyLongField

/-! # A polynomial certificate for the regular differential identity -/

namespace PhaseTwo.Manuscript.Long
noncomputable section
open CharTwo CharTwo.Local CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
open PhaseTwo.Rep PhaseTwo.Manuscript.Local PhaseTwo.Manuscript.Local.Stabilization
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A : Type} [Field K] [CharP K 2]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
    {W J I : Type} [AddCommGroup W] [Module K W] [Fintype J] [Fintype I]
    {P : Law K W J} {y : G.lie} {hy : G.rsq y = 0}

open MvPolynomial

/-- The numerator and common denominator before localization at the origin. -/
structure Lift (hy : G.rsq y = 0) (P : Law K W J) where
  f : W → G.lie
  slope : W → G.lie
  d : W → K
  rep : W →ₗ[K] G.lie
  at_zero : f 0 = y
  d_zero : d 0 = 1
  regular : Reg (fun z => d (coordVec P.basis z))
  first : DAt (id : tangentSpace (O K J) → _)
    (fun z => f (coordVec P.basis z)) (fun a => rep (coordDir P.basis a))
  along : ∀ w, DAt (fun _ : Unit => fieldAt P w) (fun z => f (coordVec P.basis z))
    (fun _ => slope w)
  square : ∀ w, G.rsq (f w) = d w ^ 2 • slope w
  ker : ∀ w, G.model.ad y (rep w) = 0
  disj : ∀ w, rep w ∈ orbitImage y → w = 0
  gen : (G.model.ad y).ker ≤ orbitImage y ⊔ rep.range

namespace Lift
variable (s : Lift hy P)

theorem polynomial [IsAlgClosed K] :
    ∃ (f : G.Q →ₐ[K] Q J K) (d : Q J K), O K J d = 1 ∧
      (O K J).comp f = G.model.atVector y ∧
      (∀ i, f (G.polyD.d (X i)) = d^2 * P.D.d (f (X i))) ∧
      ∀ (a : tangentSpace (O K J)) i,
        a.val (f (X i)) = G.lieBasis.coord i (s.rep (coordDir P.basis a)) := by
  obtain ⟨d,hd⟩ := s.regular LinearMap.id
  obtain ⟨f,hf,hf'⟩ := s.first.arrow G.lieBasis
  have hv (w : W) : (P.atVector w).comp f = G.model.atVector (s.f w) := by
    rw [hf]
    exact congrArg (fun t => atVec G.lieBasis (s.f t)) (coords_at P w)
  have ha (i) (w : W) : P.atVector w (f (X i)) = G.lieBasis.coord i (s.f w) :=
    (DFunLike.congr_fun (hv w) (X i)).trans (G.model.atVector_X _ i)
  refine ⟨f,d,?_,?_,fun i => ?_,fun a i => ?_⟩
  · exact (hd _).trans ((congrArg s.d (coords_zero P)).trans s.d_zero)
  · rw [hf]
    exact congrArg (atVec G.lieBasis) ((congrArg s.f (coords_zero P)).trans s.at_zero)
  · apply test P
    intro w
    have hwd : P.atVector w d = s.d w := (hd _).trans (congrArg s.d (coords_at P w))
    have hδ := fieldAt_value P s.f s.slope w (s.along w) (G.lieBasis.coord i) (ha i)
    rw [← AlgHom.comp_apply,hv,G.model.atVector_d_X,G.model_rsq,s.square,
      map_mul,map_pow,hwd,hδ]
    exact (G.lieBasis.coord i).map_smul _ _
  · exact (coordDir_coord G.lieBasis (differential f (O K J) a) i).symm.trans
      (congrArg (G.lieBasis.coord i) (hf' a))

end Lift

end
end PhaseTwo.Manuscript.Long
