import PhaseTwo.ManuscriptEarlyElevenFrame

/-! # Involutions fixing a root act trivially on its two lines -/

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

open CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.Rigidity
open CharTwo.Extension2C.ParabolicNonzeroWeights

theorem fixes_weight (rank : d.RootRank) {g : G.Point K} {w : Module.End ℤ F.P}
    (hw : F.Implements g w) (hg : g*g = 1) (ha : a ∈ d.signedRoots)
    (hf : w a = a) {v : G.lie} (hv : F.T.Weight a v) : localAd g v = v := by
  by_cases hz : v = 0
  · rw [hz,map_zero]
  have hm := hw.adjoint hv
  rw [hf] at hm
  obtain ⟨c,hc⟩ := rank.spans (d.signedRoot_ne ⟨_,ha⟩) hv hz hm
  have hs : (c^2 : K) • v = (1:K) • v := by
    rw [pow_two,← smul_smul,← hc,← map_smul,← hc,← localAd_mul,hg,localAd_one,one_smul]
  have he : c^2 = 1 := smul_left_injective K hz hs
  have hu : c = 1 := (sq_eq_one_iff.mp he).elim id fun h =>
    h.trans (neg_eq_iff_add_eq_zero.mpr (CharTwo.add_self_eq_zero _))
  rw [hc,hu,one_smul]

theorem fixes_pair (rank : d.RootRank) {g : G.Point K} {w : Module.End ℤ F.P}
    (hw : F.Implements g w) (hg : g*g = 1) (ha : a ∈ d.roots)
    (hf : w a = a) (r : d.Root a) : move g (vectors r) = vectors r :=
  Prod.ext (fixes_weight rank hw hg (positive_signed ha) hf r.plus.vector_weight)
    (fixes_weight rank hw hg (negative_signed ha) (by rw [map_neg,hf]) r.minus.vector_weight)

theorem commutes_root (rank : d.RootRank) (hd : d.NoDouble)
    {g : G.Point K} {w : Module.End ℤ F.P}
    (hw : F.Implements g w) (hg : g*g = 1) (ha : a ∈ d.roots)
    (hf : w a = a) (r : d.Root a) : g * r.n = r.n * g := by
  have he := conjugated_n rank.support hd ha hw hg hf (fixes_pair rank hw hg ha hf r)
  exact (calc
    g * r.n = g * r.n * g * g := by rw [mul_assoc,hg,mul_one]
    _ = r.n * g := by rw [he])

end
end PhaseTwo.Manuscript.Parabolic
