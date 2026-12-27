import PhaseTwo.CartanLabelField
import PhaseTwo.GaloisLabelEquiv

/-!
# Comparing the labels, dimensions and stabilizer fields for any two choices

No relation between the two given splitting fields or their algebraically
closed comparison fields is required.
-/
namespace PhaseTwo.WeightBlock
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice GroundSection
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} [CommRing R] [Algebra K R]
variable {E L : Type} [Field E] [Algebra K E] [CharP E 2]
    [Field L] [Algebra E L] [CharP L 2] [IsAlgClosed L]
    {F : ((G.extendField E).extendField L).Flag} {d : F.Data}
    {X : G.AlgebraAction R} {J : ℤ → Submodule K R} {P : ℕ → Submodule K R}
namespace Chart
variable (u : Chart X J P d)
variable [Algebra.FiniteType K A] (red : G.Reductive)
    {σ : (splitTorus E F.rank).Hom (G.extendField E).frobeniusTwist} (hs : UpperField.Matches F σ)
variable [FiniteDimensional K E] [IsGalois K E]

variable {D M : Type} [Field D] [Algebra K D] [CharP D 2] [FiniteDimensional K D] [IsGalois K D]
    [Field M] [Algebra D M] [CharP M 2] [IsAlgClosed M]
    {B : ((G.extendField D).extendField M).Flag} {e : B.Data}
    {τ : (splitTorus D B.rank).Hom (G.extendField D).frobeniusTwist}
    (v : Chart X J P e) (ht : UpperField.Matches B τ)

def compare : (u.system red hs).Index ≃ (v.system red ht).Index :=
  (u.labels red hs).trans (v.labels red ht).symm

theorem compare_label (a : (u.system red hs).Index) :
    v.labels red ht (u.compare red hs v ht a) = u.labels red hs a :=
  (v.labels red ht).apply_symm_apply _

theorem compare_part (a : (u.system red hs).Index) :
    (v.system red ht).piece (u.compare red hs v ht a) = (u.system red hs).piece a :=
  congrArg part (u.compare_label red hs v ht a)

theorem compare_iff (a : (u.system red hs).Index) (b : (v.system red ht).Index) :
    u.compare red hs v ht a = b ↔ (u.system red hs).piece a = (v.system red ht).piece b := by
  rw [← u.part_labels,← v.part_labels,(u.canonical red hs).distinguishes,← u.compare_label red hs v ht]
  exact (v.labels red ht).injective.eq_iff.symm

theorem fields (i : d.Λ) (j : e.Λ)
    (h : (u.system red hs).piece ((u.system red hs).index i) =
      (v.system red ht).piece ((v.system red ht).index j)) :
    ∃! f : (u.system red hs).field i ≃ₐ[K] (v.system red ht).field j,
      ∀ T : endomorphisms X J,
        f ((u.system red hs).evaluation (u.commutant red hs) i T) =
          (v.system red ht).evaluation (v.commutant red ht) j T := by
  have he : (u.system red hs).projection ((u.system red hs).index i) =
      (v.system red ht).projection ((v.system red ht).index j) :=
    congrArg Subtype.val (((u.canonical red hs).distinguishes
      (a := u.labels red hs ((u.system red hs).index i))
      (b := v.labels red ht ((v.system red ht).index j))).mp h)
  let s := u.system red hs
  let t := v.system red ht
  exact ⟨s.fieldIso t (u.commutant red hs) (v.commutant red ht) he,
    s.fieldIso_evaluation t (u.commutant red hs) (v.commutant red ht) he,
    fun f hf => s.fieldIso_unique t (u.commutant red hs) (v.commutant red ht) he f hf⟩

end Chart
end
end PhaseTwo.WeightBlock
