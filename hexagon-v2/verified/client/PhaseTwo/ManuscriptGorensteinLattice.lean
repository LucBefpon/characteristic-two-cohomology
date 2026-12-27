import PhaseTwo.ManuscriptGorensteinLines

/-!
# The factor of two in the moving lattice
-/
namespace PhaseTwo.ManuscriptGorenstein
noncomputable section
open CharTwo CharTwo.Symbol CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.OrbitAndOrdinary CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.ManuscriptOrdinary
open _root_.PhaseTwo.ManuscriptNormal
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C} {i : B →ₐ[K] C}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {a b : F.P}
open CharTwo.Extension.FaceData CharTwo.OrbitLattice CharTwo.AstraSprint
open CharTwo.AstraSprint.FaceRegular
variable {J : Finset F.P}

def moving (w : F.P ≃ₗ[ℤ] F.P) : AddSubgroup F.P :=
  (LinearMap.range (LinearMap.id - w.toLinearMap)).toAddSubgroup

theorem mem_moving (v : F.P) : v ∈ moving w ↔ ∃ b, v = b - w b :=
  exists_congr fun _ => eq_comm

theorem index (he : antiFixed w = faceLattice d J) :
    LatticeCut.finiteIndex (face d J) (moving w) := by
  let T := AddSubgroup.closure (face d J : Set F.P)
  have ht : T ≤ (antiFixed w).toAddSubgroup := by
    rw [he]
    exact (AddSubgroup.closure_le _).mpr fun _ h =>
      (mem_face_iff_faceLattice_dominant.mp h).1
  have hl : (OrbitLattice.doubles T.toIntSubmodule).toAddSubgroup ≤ (moving w).addSubgroupOf T := by
    intro x hx
    obtain ⟨y,rfl⟩ := (OrbitLattice.mem_doubles T.toIntSubmodule x).mp hx
    have hy := (mem_antiFixed w _).mp (ht y.property)
    change y.val + y.val ∈ moving w
    exact (mem_moving _).mpr ⟨y.val,by rw [hy,sub_neg_eq_add]⟩
  have hi : (OrbitLattice.doubles T.toIntSubmodule).toAddSubgroup.index ≠ 0 := by
    change Nat.card (T.toIntSubmodule ⧸ OrbitLattice.doubles T.toIntSubmodule) ≠ 0
    rw [doubles_index]
    exact pow_ne_zero _ (by decide)
  exact ne_zero_of_dvd_ne_zero hi (AddSubgroup.index_dvd_of_le hl)

theorem cut_iff (he : antiFixed w = faceLattice d J) (hw : Function.Involutive w) (v : F.P) :
    v ∈ Manuscript.Cartan.Cut d J (moving w) ↔
    d.Dominant v ∧ ∃ b, v = b - w b := by
  change (v ∈ face d J ∧ v ∈ moving w) ↔ _
  rw [mem_face_iff_faceLattice_dominant,← he,mem_moving]
  refine ⟨fun h => ⟨h.1.2,h.2⟩,?_⟩
  rintro ⟨hd,b,rfl⟩
  exact ⟨⟨sub_apply_mem_antiFixed w hw b,hd⟩,b,rfl⟩

end
end PhaseTwo.ManuscriptGorenstein
