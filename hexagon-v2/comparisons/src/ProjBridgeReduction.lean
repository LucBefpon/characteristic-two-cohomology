import ProjBridgeActive
import ProjBridgeModel

/-! The active-coordinate reduction is a homeomorphism of closed
projective loci and preserves every local homogeneous fraction, also
in positive degrees. -/
noncomputable section
namespace ProjBridge.ProjectiveSpace
open MvPolynomial PrimeSpectrum
attribute [local instance] MvPolynomial.gradedAlgebra ProjectiveIdeal.fraction nonempty
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 160000

variable {K ι : Type} [Field K] (J : ProjectiveSpace ι K) (k : J.Active)

def locus : Set (ProjectiveSpace ι K) := {q | J.val.asIdeal ≤ q.val.asIdeal}

theorem locus_closed : IsClosed J.locus :=
  (isClosed_zeroLocus (J.val.asIdeal : Set (MvPolynomial ι K))).preimage continuous_subtype_val

def trim (q : J.locus) : (J.reduced.coordinates k).Model :=
  ⟨⟨comap J.keep.toRingHom q.val.val,
    homogeneous_comap J.keep J.keep_homogeneous q.val.property.1,by
      obtain ⟨i,hi⟩ := q.val.property.2
      have hq : J.val.asIdeal ≤ q.val.val.asIdeal := q.property
      let j : J.Active := ⟨i,fun h => hi (hq h)⟩
      refine ⟨j,?_⟩
      change J.keep (X j) ∉ q.val.val.asIdeal
      rw [J.keep_X]
      exact hi⟩,by
    change (J.reduced.coordinates k).homogeneousIdeal ≤ _
    rw [J.reduced.recover]
    have hq : J.val.asIdeal ≤ q.val.val.asIdeal := q.property
    exact fun _ hf => hq hf⟩

def pad (q : (J.reduced.coordinates k).Model) : J.locus :=
  ⟨⟨comap J.project.toRingHom q.val.val,
    homogeneous_comap J.project J.project_homogeneous q.val.property.1,by
      obtain ⟨i,hi⟩ := q.val.property.2
      refine ⟨i.val,?_⟩
      change J.project (X i.val) ∉ q.val.val.asIdeal
      rw [J.project_X]
      exact hi⟩,by
    have hq : (J.reduced.coordinates k).homogeneousIdeal ≤ q.val.val.asIdeal := q.property
    rw [J.reduced.recover] at hq
    intro f hf
    exact hq (show J.project f ∈ J.reduced.point.asIdeal from (J.project_test le_rfl f).mpr hf)⟩

theorem pad_trim (q : J.locus) : J.pad k (J.trim k q) = q := by
  apply Subtype.ext
  apply Subtype.ext
  apply PrimeSpectrum.ext
  exact Ideal.ext (J.project_test q.property)

theorem trim_pad (q : (J.reduced.coordinates k).Model) : J.trim k (J.pad k q) = q := by
  apply Subtype.ext
  apply Subtype.ext
  apply PrimeSpectrum.ext
  apply Ideal.ext
  intro f
  change J.project (J.keep f) ∈ q.val.val.asIdeal ↔ _
  rw [J.project_keep]

def reduction : J.locus ≃ₜ (J.reduced.coordinates k).Model where
  toFun := J.trim k
  invFun := J.pad k
  left_inv := J.pad_trim k
  right_inv := J.trim_pad k
  continuous_toFun := ((continuous_comap J.keep.toRingHom).comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _ |>.subtype_mk _
  continuous_invFun := ((continuous_comap J.project.toRingHom).comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _ |>.subtype_mk _

def coordinates (i : ι) : J.reduced.functionField k := aeval (J.reduced.x k) (J.project (X i))

theorem coordinates_active (i : J.Active) : J.coordinates k i.val = J.reduced.x k i := by
  rw [coordinates,J.project_X,aeval_X]

theorem coordinates_inactive {i : ι} (hi : X i ∈ J.val.asIdeal) : J.coordinates k i = 0 := by
  rw [coordinates,J.project_inactive hi,map_zero]

theorem evaluate (f : MvPolynomial ι K) :
    aeval (J.coordinates k) f = aeval (J.reduced.x k) (J.project f) :=
  DFunLike.congr_fun (aeval_unique ((aeval (J.reduced.x k)).comp J.project)).symm f

theorem evaluate_keep (f : MvPolynomial J.Active K) :
    aeval (J.coordinates k) (J.keep f) = aeval (J.reduced.x k) f := by
  rw [J.evaluate,J.project_keep]

/-- Homogeneous fractions computed before or after deleting zero
coordinates give the same subset of the same function field. -/
theorem fraction_iff (n : ℕ) (q : J.locus) (z : J.reduced.functionField k) :
    (J.reduced.coordinates k).FractionAt n (J.reduction k q) z ↔
      ∃ (m : ℕ) (f g : MvPolynomial ι K), f.IsHomogeneous (n+m) ∧ g.IsHomogeneous m ∧
        g ∉ q.val.val.asIdeal ∧ z = aeval (J.coordinates k) f / aeval (J.coordinates k) g := by
  constructor
  · rintro ⟨m,f,g,hf,hg,hn,he⟩
    refine ⟨m,J.keep f,J.keep g,J.keep_homogeneous _ _ hf,J.keep_homogeneous _ _ hg,hn,?_⟩
    rw [J.evaluate_keep,J.evaluate_keep]
    exact he
  · rintro ⟨m,f,g,hf,hg,hn,he⟩
    rw [J.evaluate,J.evaluate] at he
    exact ⟨m,J.project f,J.project g,J.project_homogeneous _ _ hf,J.project_homogeneous _ _ hg,
      mt (J.project_test q.property g).mp hn,he⟩

end ProjBridge.ProjectiveSpace
end
