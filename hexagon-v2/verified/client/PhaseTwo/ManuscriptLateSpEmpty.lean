import PhaseTwo.ManuscriptLateSpRecognition

/-! # Theorem 12.6, rank zero and the empty product

When the semisimple diagram is empty there are no characters and no
root groups. Point separation extends triviality to every test algebra.
The zero-dimensional symplectic form represents this terminal group.
-/
namespace PhaseTwo.ManuscriptLate.Sp
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data}
open CharTwo.PhaseTwo.AC
open CharTwo.Symbol CharTwo.Highest CharTwo.AstraSprint.Lines
open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open Orthogonal (Slot Space Model vec mate e f)
variable {lam α : F.P} {p : d.RootGroups}

theorem empty_matrix [Algebra K R] (x : (group K 0).Point R) : x = 1 := by
  apply (points K 0 R).injective
  apply Subtype.ext
  ext i
  have hi : i.val < 2*0 := i.isLt
  omega

def to_empty (G : AffineGroup K A) : G.Hom (group K 0) where
  pull := (1 : (group K 0).Point A).eval
  product _ _ := (empty_matrix _).trans (empty_matrix _).symm

variable [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K]
theorem rank_zero (red : G.Reductive) (hi : Function.Injective (restriction d))
    (hn : IsEmpty (Node d)) : Nonempty (G.Isomorphism (group K 0)) := by
  let := red.domain
  have hg : ∀ g : G.Point K, g = 1 := by
    obtain ⟨r,h⟩ := root_structure K G red F d
    apply by_simple red (r.rootGroups h) (fun g => g = 1) rfl
    · intro t g he
      have ht : t = 1 := by
        apply character_separates_points
        intro a
        have ha : a = 0 := hi (funext fun i => (hn.false i).elim)
        rw [ha,character_zero,character_zero]
      rw [ht,map_one,he,one_mul]
    intro i
    exact (hn.false i).elim
  let := finite K 0
  apply isomorphism (π := to_empty G) ((group K 0).separating_of_smooth (smooth K 0))
  · exact fun y => ⟨1,(map_one _).trans (empty_matrix y).symm⟩
  intro S _ _ x y _
  have he (z : G.Point S) : z = 1 := by
    apply one_of_vanish
    intro a ha
    have hz : a = 0 := by
      apply G.separating_of_smooth red.smooth
      intro g
      rw [hg g,Point.one_eval,(G.mem_m _).mp ha,map_zero,map_zero]
    rw [hz,map_zero]
  exact (he x).trans (he y).symm
end
end PhaseTwo.ManuscriptLate.Sp
