import PhaseTwo.GroundCharacterLevi

/-! # All three Levi kernels have the same ground characters -/
namespace PhaseTwo.GroundCharacter
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.AffineGroup.Flag.Data
open UpperField HeightField HeightKernel FrobeniusAction GroundSection
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
open GroundFiltration
open CharTwo.AstraSprint.Levi (IsLevi)
variable {K A B L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {H : AffineGroup K A} {G : AffineGroup K B} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] {ι : H.Hom G}
    (redH : H.Reductive) (red : G.Reductive)
    (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K)))
variable {F : (H.extendField L).Flag} {σ : (splitTorus K F.rank).Hom H.frobeniusTwist}
    (d : F.Data) (hs : Matches F σ)

omit [CharP K 2] in
theorem map_of_iff {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    (e : R ≃ₐ[K] S) (P : Submodule K R) (Q : Submodule K S)
    (he : ∀ x, e x ∈ Q ↔ x ∈ P) : P.map e.toLinearMap = Q := by
  apply Submodule.ext
  intro y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (he _).mpr hx
  obtain ⟨x,rfl⟩ := e.surjective y
  exact fun hx => ⟨x,(he _).mp hx,rfl⟩

section
variable {r : ℕ} (τ : (splitTorus K r).Hom H.frobeniusTwist)

theorem bar_kernel_eq (ι : H.Hom G) (q : ℕ) :
    barKernelChar red τ ι q = extKernelChar red τ ι q := by
  have hr : RationalIso (derived red.smooth) (bar red.smooth) G.barExt.symm :=
    ⟨derived_to_bar red.smooth,bar_to_derived red.smooth⟩
  exact (by_iso τ (along_equiv ι.frobeniusTwist hr)
    (map_of_iff G.barExt.symm (extKernel ι q) (barKernel ι q) (fun x =>
      and_congr (bar_mem G q x) (bar_mem_ker ι x)))
    (finite_intersection (ABDimension.finite_degree red q))
    (finite_intersection (ABDimension.bar_finite red q))).symm

include redH hι in
theorem tate_kernel_eq (q : ℕ) :
    tateKernelChar red τ ι q = extKernelChar red τ ι q := by
  have hr : RationalIso (derived red.smooth) (tate red.smooth) (splitting red) :=
    ⟨splitting_forward red,splitting_backward red⟩
  exact (by_iso τ (along_equiv ι.frobeniusTwist hr)
    (map_of_iff (splitting red) (extKernel ι q) (tateKernel ι red q) (fun x =>
      and_congr (tate_mem red q x) (tate_mem_ker redH ι red hι x)))
    (finite_intersection (ABDimension.finite_degree red q))
    (finite_intersection (ABDimension.tate_finite red q))).symm

end

include redH hι hs d

theorem restriction_series :
    Formal.sum (extChar red (ι.frobeniusTwist.comp σ)) id Formal.locallyFinite_id =
      Formal.sum (extKernelChar red σ ι) id Formal.locallyFinite_id + sectionSeries redH d σ := by
  rw [← (series hs redH d).ext]
  apply Formal.ext
  intro q
  rw [map_add,Formal.coefficient_id,Formal.coefficient_id,Formal.coefficient_id,
    restriction redH red hι d hs]

theorem bar_restriction :
    Formal.sum (barChar red (ι.frobeniusTwist.comp σ)) id Formal.locallyFinite_id =
      Formal.sum (barKernelChar red σ ι) id Formal.locallyFinite_id + sectionSeries redH d σ := by
  rw [funext (bar_eq red _),funext (bar_kernel_eq red σ ι)]
  exact restriction_series redH red hι d hs

theorem tate_restriction :
    Formal.sum (tateChar red (ι.frobeniusTwist.comp σ)) id Formal.locallyFinite_id =
      Formal.sum (tateKernelChar red σ ι) id Formal.locallyFinite_id + sectionSeries redH d σ := by
  rw [funext (tate_eq red _),funext (tate_kernel_eq redH red hι σ)]
  exact restriction_series redH red hι d hs

end
end PhaseTwo.GroundCharacter
