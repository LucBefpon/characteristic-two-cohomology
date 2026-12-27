import PhaseTwo.ManuscriptLateOrthogonalAction

/-! # Theorem 12.6, regularity of the extra coordinate

The defect on a vector weight space has twice that weight under
conjugation up to sign. Neither twice a vector weight nor its negative
is a root in the two orthogonal series. Hence the differential at the
identity vanishes. The defect formula propagates this to every translate.
-/
namespace PhaseTwo.ManuscriptLate.Orthogonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} [CharP K 2]
variable [Algebra.FiniteType K A] [IsAlgClosed K]

structure VectorWeights (M : Model G n) (d : F.Data) (μ : Slot n → F.P) : Prop where
  scale : ∀ t a, M.op (F.T.τ t) (vec K a) = (character (μ a) t : K) • vec K a
  nonzero : ∀ a, -μ a + -μ a ≠ 0
  noRoot : ∀ a, -μ a + -μ a ∉ d.signedRoots

theorem no_jet (red : G.Reductive) {μ : F.P} (hμ : μ ≠ 0) (hr : μ ∉ d.signedRoots)
    {a : A} (ha : ∀ t, (AffineGroup.conjugate (F.T.τ t)⁻¹).pull a =
      (character μ t : K) • a) (v : G.lie) : v.val.lin a = 0 := by
  change v ∈ LinearMap.ker (G.jetCovector a)
  apply d.weightProj_induction
  intro b
  let x := d.weightProj b v
  have hx : F.T.Weight b x := d.weightProj_weight _ _
  rw [LinearMap.mem_ker,G.jetCovector_apply]
  change x.val.lin a = 0
  by_contra hn
  have he : b = μ := by
    by_contra hh
    obtain ⟨t,ht⟩ := Lattice.separate (K := K) hh
    have h := congrArg (G.jetCovector a) (hx t)
    rw [map_smul,G.jetCovector_apply,G.jetCovector_apply,localAd,Hom.tangent_apply,ha,
      map_smul] at h
    exact ht (Units.ext (smul_left_injective K hn h.symm))
  apply hr
  rw [← he]
  exact (d.signed_roots red _).mpr ⟨he.symm ▸ hμ,x,fun hz => hn (by rw [hz];rfl),hx⟩

namespace VectorWeights
variable {M : Model G n} {μ : Slot n → F.P} (h : VectorWeights M d μ)
include h

omit [Algebra.FiniteType K A] [IsAlgClosed K] [CharP K 2] in
theorem torus (a : Slot n) (t : TorusPoints K F.rank) :
    (F.T.τ t).eval (M.defectColumn a) = 0 := by
  rw [M.defect_eval,h.scale,quad_smul,quad_vec,mul_zero]

theorem differential (red : G.Reductive) (a : Slot n) (v : G.lie) :
    v.val.lin (M.defectColumn a) = 0 := by
  apply no_jet red (h.nonzero a) (h.noRoot a)
  intro t
  apply G.separating_of_smooth red.smooth
  intro g
  rw [localAd_pull,map_smul,smul_eq_mul,M.defect_eval,M.defect_eval,mul_assoc,
    M.mul,M.defect_apply]
  simp only [h.torus,mul_zero,Finset.sum_const_zero,add_zero,M.mul,← map_inv,h.scale,
    map_smul,quad_smul,character_add,character_neg,character_inv,Units.val_mul,pow_two]

theorem square (red : G.Reductive) (a : Slot n) :
    ∃ x : A, x^2 = M.defectColumn a := by
  apply (mem_squares_iff (K := K) _).mp
  have sep := G.separating_of_smooth red.smooth
  apply smooth_square sep red.smooth
  intro v
  apply sep
  intro g
  rw [map_zero,← G.regular_apply,value sep,M.translate red,map_add,h.differential red,
    zero_add,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul,pow_two,v.property,CharTwo.add_self_eq_zero,smul_zero]

end VectorWeights
end
end PhaseTwo.ManuscriptLate.Orthogonal
