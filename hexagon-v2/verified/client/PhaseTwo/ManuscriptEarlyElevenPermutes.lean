import PhaseTwo.ManuscriptEarlyElevenFrame

/-! # Permutation of the signed coordinate vectors -/

namespace PhaseTwo.Manuscript.Parabolic
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.FaceData CharTwo.Extension2C.ParabolicSubalgebra CharTwo.Lattice
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b c : F.P}

open CharTwo.Extension.Rigidity
open CharTwo.Extension2C.ParabolicNonzeroWeights

variable {g h : G.Point K} {w z : Module.End ℤ F.P}

def Permutes (p : d.RootGroups) (g : G.Point K) (w : Module.End ℤ F.P) : Prop :=
  ∀ a, ∀ ha : a ∈ d.signedRoots, ∃ hwa : w a ∈ d.signedRoots,
    localAd g (rootVec p a ha) = rootVec p (w a) hwa

omit [Algebra.FiniteType K A] in
theorem Permutes.at_root (hg : Permutes p g w) (ha : a ∈ d.signedRoots)
    (hb : b ∈ d.signedRoots) (he : w a = b) :
    localAd g (rootVec p a ha) = rootVec p b hb := by
  subst b
  exact (hg a ha).choose_spec

omit [Algebra.FiniteType K A] in
theorem Permutes.mul (hg : Permutes p g w) (hh : Permutes p h z) :
    Permutes p (g*h) (w*z) := by
  intro a ha
  obtain ⟨hz,he⟩ := hh a ha
  obtain ⟨hw,hf⟩ := hg _ hz
  exact ⟨hw,by rw [localAd_mul,he];exact hf⟩

omit [Algebra.FiniteType K A] in
theorem Permutes.pair (hg : Permutes p g w) (hp : p.RootSpaces) (ha : a ∈ d.roots)
    (hb : w a ∈ d.roots) : move g (vectors (p.root a ha)) = vectors (p.root _ hb) := by
  have h₁ := hg.at_root (negative_signed ha) (negative_signed hb) (map_neg _ a)
  have h₂ := hg.at_root (positive_signed ha) (positive_signed hb) rfl
  rw [rootVec_of_neg p hp ha,rootVec_of_neg p hp hb] at h₁
  rw [rootVec_of_pos p ha,rootVec_of_pos p hb] at h₂
  exact Prod.ext h₁ h₂

omit [Algebra.FiniteType K A] in
theorem swap (ha : a ∈ d.roots) (r : d.Root a) :
    localAd r.n r.plus.vector = r.minus.vector ∧ localAd r.n r.minus.vector = r.plus.vector := by
  have hm : localAd r.n r.plus.vector = r.minus.vector := by
    rw [← conjugated_vector r.implements (Root.n_sq r) r.plus (d.reflection_neg a ha)]
    apply Subtype.ext
    apply Dual.ext
    intro f
    rw [Parameter.vector_apply,Parameter.vector_apply]
    apply congrArg (fun q : Polynomial K => q.coeff 1)
    apply Polynomial.funext
    intro t
    rw [← Point.specializeAt_eval,← Point.specializeAt_eval,Parameter.path_at,r.minus.path_at]
    exact congrArg (fun g : G.Point K => g.eval f) (Root.n_conj_plus r ha t)
  exact ⟨hm,by rw [← hm,← localAd_mul,Root.n_sq,localAd_one]⟩

end
end PhaseTwo.Manuscript.Parabolic
