import SpinImageComponent
import SpinSplitLie
import PhaseTwo.ManuscriptPicardCompoundComodule
import CharTwo.VertexMatrixConeRing

/-!
# The tautological representation of the special group

Use the release's representation and matrix-cone machinery for the actual
matrix coefficients. The Lie image is SO.Lie as soon as the full
component calculation applies.
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open PhaseTwo.ManuscriptPicard.Unipotent.Compound
open SO (Index End)
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option synthInstance.maxHeartbeats 150000
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {n : ℕ} {alt : Bool} [CharP K 2]

abbrev basis (K : Type) [Field K] (n : ℕ) (alt : Bool) := Pi.basisFun K (Index n alt)

variable (K n alt)
theorem multiplicative :
    Multiplicative (special K n alt) (toMatrix (special K n alt).generic) := by
  constructor
  · exact map_one (toMatrix (K := K) (n := n) (alt := alt) (R := K))
  rw [← universal_product]
  exact map_mul toMatrix _ _

def natural : (special K n alt).Representation (SO.Space n alt K) :=
  represent (basis K n alt) (multiplicative K n alt)

variable {K n alt}
theorem natural_point (x : (special K n alt).Point R) :
    (natural K n alt).pointMatrix (basis K n alt) R x = toMatrix x :=
  represent_matrix (basis K n alt) (multiplicative K n alt) x

theorem natural_entry (i j : Index n alt) :
    (natural K n alt).entry (basis K n alt) i j =
      (inclusion K n alt).pull (entry K n alt i j) :=
  congrArg (fun m => m i j) (natural_point (special K n alt).generic)

theorem natural_faithful (K : Type) [Field K] [CharP K 2] (n : ℕ) (alt : Bool) :
    (natural K n alt).FaithfulOnTests := by
  intro S _ _ g h he
  apply toMatrix_injective
  rw [← natural_point,← natural_point,pointMatrix_onTest,pointMatrix_onTest,he]

theorem natural_lie (x : (special K n alt).lie) :
    (natural K n alt).lieMatrix (basis K n alt) x =
    lieMatrix ((inclusion K n alt).tangent x) := by
  ext i j
  change x.val.lin ((natural K n alt).entry (basis K n alt) i j) = _
  rw [natural_entry]
  rfl

def Full (K : Type) [Field K] [CharP K 2] (n : ℕ) (alt : Bool) : Prop :=
  Function.Surjective (inclusion K n alt).tangent

theorem full_of_dimension [IsAlgClosed K] [Algebra.FiniteType K A] [IsDomain A]
    {π : G.Hom (ambient K n alt)} (hs : G.Smooth) (hk : KernelControl π)
    (hd : Module.finrank K (ambient K n alt).lie ≤ Module.finrank K G.lie) :
    Full K n alt := by
  let := finite K n alt
  let := special_finite K n alt
  let := (special K n alt).finite_lie
  let := (ambient K n alt).finite_lie
  have hi : Function.Injective (inclusion K n alt).tangent := hull_tangent_inj _
  have h := image_dim hs hk
  rw [image_is_component hs hk hd] at h
  have he := le_antisymm (LinearMap.finrank_le_finrank_of_injective hi) (hd.trans h)
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi

theorem Full.lie (h : Full K n alt) (T : End n alt K) :
    (∃ x : (special K n alt).lie, (natural K n alt).lieMatrix (basis K n alt) x = T) ↔
    SO.Lie T := by
  rw [← lieMatrix_range]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,(natural_lie x).symm⟩
  rintro ⟨y,rfl⟩
  obtain ⟨x,rfl⟩ := h y
  exact ⟨x,natural_lie x⟩

theorem Full.tangent (h : Full K n alt) (T : End n alt K) :
    T ∈ (natural K n alt).tangentImage (basis K n alt) K ↔ SO.Lie T := by
  rw [← h.lie,(natural K n alt).mem_tangentImage]
  exact ⟨fun ⟨v,hv,he⟩ => ⟨⟨Dual.ofLin _ v,hv⟩,he⟩,fun ⟨x,he⟩ =>
    ⟨x.val.lin,lie_derives x,he⟩⟩

end
end PhaseTwo.ManuscriptLate.SpinComparison
