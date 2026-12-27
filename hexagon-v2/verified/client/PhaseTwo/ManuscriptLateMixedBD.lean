import PhaseTwo.ManuscriptLateMixedPfaffian

/-! # Corollary 12.5, the simply connected factors of types B and D -/
namespace PhaseTwo.ManuscriptLate.Mixed
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.AstraSprint.Lines
open PhaseTwo.DerivedCover PhaseTwo.Rep
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
variable {K A B R S C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {H : AffineGroup K B} {L : AffineGroup K C}
    {f : R →ₐ[K] A} {g : S →ₐ[K] B}

open CharTwo.ExtensionA204.ConcreteExamples
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {F : G.Flag} {d : F.Data} {n r : ℕ} {alt : Bool} (M : Orthogonal.Vector d n alt)

theorem bounded (hr : 1 ≤ r) (hn : r ≤ n) (he : alt = true → Even r)
    (h : ∀ x, G.rsq x = 0 → (M.op x).rank ≤ r) : Stable K G.Cone := by
  have hz : Function.Injective (M.out r) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    have hh : y ∈ M.preideal r := Ideal.Quotient.eq_zero_iff_mem.mp hy
    rw [M.preideal_zero h] at hh
    exact hh
  let u := AlgEquiv.ofBijective (M.out r) ⟨hz,Ideal.Quotient.mkₐ_surjective _ _⟩
  exact Stable.of_iso (u.trans (M.iso hr hn he).symm) (double K n r alt)

include M in
theorem source_BD : Stable K G.Cone := by
  have hn := M.c.size
  by_cases h : alt = true → Even n
  · exact bounded M (r := n) (by omega) le_rfl h (fun _ hx => (M.full hx).2)
  push Not at h
  obtain ⟨j,hj⟩ := h.2
  exact bounded M (r := n-1) (by omega) (by omega) (fun _ => ⟨j,by omega⟩)
    (fun _ hx => M.odd_rank hx h.1 ⟨j,hj⟩)

end
end PhaseTwo.ManuscriptLate.Mixed
