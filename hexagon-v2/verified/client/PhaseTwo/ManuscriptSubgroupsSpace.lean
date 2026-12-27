import PhaseTwo.ManuscriptSubgroupsChart

/-! # Corollary 10.3, the closed upper subgroup is an affine space -/
namespace PhaseTwo.ManuscriptSubgroups
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice PhaseTwo.Manuscript.Forms PhaseTwo.ManuscriptSpringer
open PhaseTwo.ManuscriptPicard.Unipotent
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [CommRing C] [Algebra K C] [Field L] [Algebra K L] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {r p : ℕ} {T : G.Torus r} {η : F.Y}

open PhaseTwo.ManuscriptSpringer (atPoint)

theorem space_of_frame [Infinite K] {ι : Type} [Fintype ι] (e : Frame F η ι) :
    Space (Hull.scheme (F.T.rising η)) := by
  obtain ⟨c,hc⟩ := chart e
  let U := F.T.rising η
  have hz (a : A) : c.patch.eval a = 0 ↔ a ∈ Hull.ideal U := by
    constructor
    · intro h x hx
      rw [← c.covers x hx,patch_eval,h,map_zero]
    intro h
    apply Highest.mvPolynomial_eq_zero_of_aeval
    intro t
    rw [← patch_eval]
    exact h _ (c.word.mem t)
  let q := Ideal.Quotient.liftₐ (Hull.ideal U) c.patch.eval (fun a ha => (hz a).mpr ha)
  have hi : Function.Injective q := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y
    obtain ⟨a,rfl⟩ := Hull.onto U y
    exact fun h => Ideal.Quotient.eq_zero_iff_mem.mpr ((hz a).mp h)
  let f : MvPolynomial ι K →ₐ[K] Hull.Coord U := MvPolynomial.aeval fun i => Hull.π U (c.coord i)
  have he : q.comp f = AlgHom.id K (MvPolynomial ι K) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,show f = _ from rfl,MvPolynomial.aeval_X,AlgHom.id_apply]
    change c.patch.eval (c.coord i) = MvPolynomial.X i
    apply sub_eq_zero.mp
    apply Highest.mvPolynomial_eq_zero_of_aeval
    intro t
    rw [map_sub,← patch_eval,hc,MvPolynomial.aeval_X,sub_self]
  have hs : Function.Surjective q := fun y => ⟨f y,DFunLike.congr_fun he y⟩
  exact ⟨Fintype.card ι,⟨(AlgEquiv.ofBijective q ⟨hi,hs⟩).trans
    (MvPolynomial.renameEquiv K (Fintype.equivFin ι))⟩⟩

variable [IsAlgClosed K] [Algebra.FiniteType K A] [IsDomain A]

theorem space (g : Geometry d) : Space (Hull.scheme (F.T.rising d.twiceRho)) := by
  obtain ⟨e,_,_⟩ := (ascending g).frame g (PhaseTwo.ManuscriptBound.root_rank g)
  exact space_of_frame e

end
end PhaseTwo.ManuscriptSubgroups
