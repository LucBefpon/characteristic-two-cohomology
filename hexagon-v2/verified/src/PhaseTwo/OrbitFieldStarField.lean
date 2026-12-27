import PhaseTwo.OrbitFieldStarAction

/-! The star stabilizer cuts out the minimal field of definition of a geometric orbit. -/
namespace PhaseTwo.OrbitFieldStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Highest CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.FaceData CharTwo.Extension.TangentAndRees
open OrbitField OrbitFieldLabels Orbit
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 890000
variable {K A L : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [Field L] [Algebra K L] [IsAlgClosed L] [CharP L 2] [Algebra.FiniteType K A]
    (red : G.Reductive)
variable [CharP K 2] {F : (G.extendField L).Flag} (d : F.Data)
open OrbitFieldMarkedPair
variable (I : coneClosures (red.extendField L))

theorem mark_field (x : L) :
    x ∈ (coneLabels red L).separable I ↔
    IsSeparable K x ∧ ∀ σ, (mark red d I).image (star red F σ) = mark red d I → σ x = x := by
  rw [LabelAction.mem_separable]
  exact and_congr_right fun _ => forall_congr' fun σ => imp_congr (fixes_mark red d σ I) Iff.rfl

theorem mark_degree :
    Module.finrank K ((coneLabels red L).separable I) =
      Nat.card (Set.range fun σ => (mark red d I).image (star red F σ)) := by
  rw [cone_closed_degree]
  apply Nat.card_congr
  apply Set.BijOn.equiv (mark red d)
  refine ⟨?_,(mark red d).injective.injOn,?_⟩
  · rintro _ ⟨σ,rfl⟩
    exact ⟨σ,mark_image red d σ I⟩
  rintro _ ⟨σ,rfl⟩
  exact ⟨_,⟨σ,rfl⟩,(mark_image red d σ I).symm⟩

theorem mark_defined (E : IntermediateField K L) :
    (∃! J, coneExtend red L E J = I) ↔
      ∀ σ ∈ E.fixingSubgroup, (mark red d I).image (star red F σ) = mark red d I := by
  rw [(OrbitFieldLabels.cone_field red L I).fixed]
  exact forall_congr' fun σ => forall_congr' fun _ => fixes_mark red d σ I

theorem mark_ground :
    (∃! J, coneBase red L J = I) ↔
      ∀ σ, (mark red d I).image (star red F σ) = mark red d I := by
  have h : (∃! J, coneBase red L J = I) ↔ ∃ J, coneBase red L J = I :=
    ⟨ExistsUnique.exists,fun e => existsUnique_of_exists_of_unique e
      (fun _ _ u v => (coneBase red L).injective (u.trans v.symm))⟩
  rw [h,cone_closed_fixed]
  exact forall_congr' fun σ => fixes_mark red d σ I

end
end PhaseTwo.OrbitFieldStar
