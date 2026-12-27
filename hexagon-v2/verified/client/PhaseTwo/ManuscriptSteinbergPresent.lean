import PhaseTwo.ManuscriptSteinbergCyclic

/-! # Every torus character occurs among the weights of a finite-dimensional rational module -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {K A B R M ι : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {r p : ℕ}

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions
variable {F : G.Flag} {d : F.Data}

open CharTwo.Symbol
namespace BigCell

variable [Infinite K]

theorem weight_present (V : Highest F) (f : V.V →ₗ[K] K) (x : V.V) (a : F.P)
    (h : ∀ t, f (V.ρ.onPoints (F.T.τ t) x) = (character a t : K)) :
    ∃ i, V.wt i = a := by
  let S := Finset.univ.image V.wt
  let c := fun i => (V.b.repr x i) • f (V.b i)
  let u := fun b => ∑ i, if V.wt i = b then c i else 0
  have ha : a ∈ S := by
    apply Lattice.present (K := K) (c := u)
    intro t
    simp only [u,Finset.smul_sum,smul_ite,smul_zero]
    rw [Finset.sum_comm,← h t]
    conv_rhs => rw [← V.b.sum_repr x,map_sum,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single_of_mem (V.wt i)
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)),ite_eq_left rfl,map_smul,V.diag,
      map_smul,map_smul,smul_comm]
    intro b _ hb
    exact ite_eq_right (Ne.symm hb)
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp ha
  exact ⟨i,hi⟩

theorem carries (sep : G.separating) (d : F.Data) (a : F.P) :
    ∃ (V : Highest F) (i : V.I), V.wt i = a := by
  obtain ⟨x,hx⟩ := F.T.character_regular a
  have hn : x ≠ 0 := by
    intro h0
    exact Units.ne_zero (character a (1 : TorusPoints K F.rank))
      ((hx 1).symm.trans (by rw [h0,map_zero]))
  obtain ⟨V,e,_,_,⟨y,hy⟩,he,_⟩ := translated sep d hn
  refine ⟨V,weight_present V (G.ε.toLinearMap.comp e) y a (fun t => ?_)⟩
  change G.ε (e (V.ρ.onPoints (F.T.τ t) y)) = _
  rw [← he,hy,← G.regular_one,G.regular_right,one_mul]
  exact hx _


end BigCell

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
