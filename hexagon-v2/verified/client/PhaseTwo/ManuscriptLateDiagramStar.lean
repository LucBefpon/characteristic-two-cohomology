import PhaseTwo.ManuscriptLateDiagramTemplate

/-! # Theorem 12.6, tracing every branch in a row of sum three -/
namespace PhaseTwo.ManuscriptLate.Diagram
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.PhaseTwo.AC CharTwo.DegreeTable
open CharTwo.Extension.FaceData PhaseTwo.ManuscriptLate.SymplecticBlocks
set_option autoImplicit false
set_option maxHeartbeats 960000
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {s : Slope d} {p x y : Node d} {m n : ℕ}
open Finset
variable [IsAlgClosed K]

theorem all_neighbors (hs : d.RootSupport) (p : Node d) (b : Fin m → Node d)
    (hi : Function.Injective b) (ht : ∑ i, off d p (b i) = 3) :
    (∀ y, 0 < off d p y → ∃ i, b i = y) ∧
    ∀ s : Slope d, (∑ i, off d p (b i) * s.v (b i)) < 2 * s.v p := by
  let S := univ.image b
  have he : ∑ i ∈ S, off d p i = 3 := (sum_image hi.injOn).trans ht
  have hb : ∑ j, off d p j ≤ 3 :=
    (sum_le_sum (fun j _ => star_compare hs p j)).trans (star_bound hs p)
  constructor
  · intro y hy
    by_contra hn
    have hy' : y ∉ S := fun h => hn (by obtain ⟨i,_,hi⟩ := mem_image.mp h; exact ⟨i,hi⟩)
    have h := (sum_le_sum_of_subset_of_nonneg (f := off d p) (subset_univ (insert y S))
      (fun i _ _ => off_nonneg hs _ _)).trans hb
    rw [sum_insert hy',he] at h
    omega
  intro s
  have h := (sum_le_sum_of_subset_of_nonneg (f := fun j => off d p j * s.v j)
      (subset_univ S) (fun i _ _ => mul_nonneg (off_nonneg hs _ _) (s.pos _).le)).trans_lt
      (s.strict p)
  rwa [show S = univ.image b from rfl,sum_image hi.injOn] at h

theorem trace_all (hs : d.RootSupport) (p : Node d) (b : Fin m → Node d)
    (hi : Function.Injective b) (ht : ∑ i, off d p (b i) = 3)
    (he : ∀ i, off d (b i) p = 1) (s : Slope d) (hv : ∀ i, s.v (b i) < s.v p) :
    ∃ f : Fan s p m, ∀ i, (f.arm i).a 1 = b i := by
  choose a ha using fun i => Ray.trace hs (hv i) (he i)
  refine ⟨⟨a,?_,?_⟩,ha⟩
  · exact fun i j h => hi ((ha i).symm.trans (h.trans (ha j)))
  intro y hy
  obtain ⟨i,rfl⟩ := (all_neighbors hs p b hi ht).1 y hy
  exact ⟨i,ha i⟩

end
end PhaseTwo.ManuscriptLate.Diagram
