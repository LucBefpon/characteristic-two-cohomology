import ProjBridgeLocusSheaf
import ProjBridgeTwistEquiv
import ProjBridgeGlobal
import ProjBridgePolar

/-! Compare the very twist on the original prime locus with fractions
and the homogeneous coordinate algebra before deleting any variables. -/
noncomputable section
namespace ProjBridge
open Char2Atlas TopologicalSpace MvPolynomial
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 165000

/-- The intrinsic algebra appearing in the global F-regularity statement
is graded-isomorphic to the algebra with these homogeneous-fraction powers.
This applies in particular to the cover of the original homogeneous prime. -/
theorem Coordinates.twist_algebra {K E Y ι : Type} [Field K] [Field E] [Algebra K E]
    [TopologicalSpace Y] [PreirreducibleSpace Y] {P : GivenSheaf K E Y}
    {T : ι → Subalgebra K E} [∀ i, IsFractionRing (T i) E]
    (p : Coordinates T) (a : P.Cover T) (i : ι) :
    ∃ (e : (p.twisting a).sectionAlgebra (p.twisting_invertible a) ≃ₐ[K] SectionAlgebra (p.hyperplane a))
      (j : ∀ n, (p.twisting a).sections (p.twisting_invertible a) n ≃ₗ[K] Global (p.hyperplane a) n),
      (∀ s n, e s n = j n (s n)) ∧ (∀ n s, nonvanishing (j n s) = nonvanishing s) := by
  have h := (((p.twisting a).frames (p.twisting_invertible a)).independent a
    (Frames.ofPower a (p.hyperplane a)) i).2
  rw [Frames.ofPower_transition] at h
  exact h

namespace ProjectiveSpace
attribute [local instance] ProjectiveIdeal.fraction nonempty
variable {K ι : Type} [Field K] (J : ProjectiveSpace ι K) (k : J.Active)

theorem reduction_eq (q : J.locus) :
    (J.reduced.coordinates k).homeomorph (J.cover k) (J.overlaps k) q = J.reduction k q := by
  apply (J.reduced.coordinates k).model_injective
  exact ((J.reduced.coordinates k).toModel_stalk (J.cover k) q).symm.trans
    (congrFun (J.stalks k) q)

/-- A function on any open is represented by a unique matching section
of O(n) exactly when locally it is a fraction in the original variables
of degree difference n, in the chosen generic trivialization. -/
theorem twist_sections (n : ℕ) (U : Opens ↥J.locus) (u : U → J.reduced.functionField k) :
    (∃! s : Power ((J.reduced.coordinates k).hyperplane (J.cover k)) n U,
      (J.reduced.coordinates k).numerator (J.cover k) s = u) ↔
    Locally u ∧ ∀ q : U, ∃ (m : ℕ) (f g : MvPolynomial ι K),
      f.IsHomogeneous (n+m) ∧ g.IsHomogeneous m ∧ g ∉ q.val.val.val.asIdeal ∧
      u q = aeval (J.coordinates k) f / aeval (J.coordinates k) g := by
  let p := J.reduced.coordinates k
  let a := J.cover k
  let h := J.overlaps k
  let e := p.param a h U
  let v := fun b => u (e.symm b)
  have hv (s : Power (p.hyperplane a) n U) :
      (p.twistEquiv a h n U s).val = v ↔ p.numerator a s = u := by
    change (fun b => p.numerator a s (e.symm b)) = v ↔ _
    refine ⟨fun he => ?_,fun he => by rw [he]⟩
    funext q
    obtain ⟨b,rfl⟩ := e.symm.surjective q
    exact congrFun he b
  have hm : v ∈ p.twists n (p.image a h U) ↔
      Locally u ∧ ∀ q : U, p.FractionAt n (J.reduction k q.val) (u q) := by
    have ht (q : U) : (e q).val = J.reduction k q.val := J.reduction_eq k _
    have hl : Locally v ↔ Locally u := by
      rw [p.locally_iff a h]
      change Locally (fun x => u (e.symm (e x))) ↔ _
      simp only [Equiv.symm_apply_apply]
    refine and_congr hl ⟨fun hb q => ?_,fun hb b => ?_⟩
    · rw [← ht]
      simpa only [v,Equiv.symm_apply_apply] using hb (e q)
    · obtain ⟨q,rfl⟩ := e.surjective b
      simp only [ht,v,Equiv.symm_apply_apply]
      exact hb q
  simp_rw [← J.fraction_iff k]
  rw [← hm]
  constructor
  · rintro ⟨s,hs,_⟩
    rw [← (hv s).mpr hs]
    exact (p.twistEquiv a h n U s).property
  · intro hb
    obtain ⟨s,hs⟩ := (p.twistEquiv a h n U).surjective ⟨v,hb⟩
    refine ⟨s,(hv s).mp (congrArg Subtype.val hs),fun t ht => ?_⟩
    exact (p.twistEquiv a h n U).injective ((Subtype.ext ((hv t).mpr ht)).trans hs.symm)

def coordinateMap : MvPolynomial ι K →ₐ[K]
    SectionAlgebra ((J.reduced.coordinates k).hyperplane (J.cover k)) :=
  ((J.reduced.coordinates k).polarMap (J.cover k)).comp J.project

theorem coordinate_kernel : RingHom.ker (J.coordinateMap k) = J.val.asIdeal := by
  apply Ideal.ext
  intro f
  change J.project f ∈ RingHom.ker ((J.reduced.coordinates k).polarMap (J.cover k)) ↔ _
  rw [Coordinates.polar_kernel _ _ (J.overlaps k),J.reduced.recover]
  exact J.project_test le_rfl f

def coordinateEquiv :
    (MvPolynomial ι K ⧸ J.val.asIdeal) ≃ₐ[K] (J.coordinateMap k).range :=
  (Ideal.quotientEquivAlgOfEq K (J.coordinate_kernel k).symm).trans
    (Ideal.quotientKerEquivRange (J.coordinateMap k))

theorem coordinate_range : (J.coordinateMap k).range =
    ((J.reduced.coordinates k).polarMap (J.cover k)).range := by
  apply SetLike.ext
  intro z
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨J.project f,rfl⟩
  · rintro ⟨g,rfl⟩
    exact ⟨J.keep g,congrArg ((J.reduced.coordinates k).polarMap (J.cover k)) (J.project_keep g)⟩

theorem coordinate_finite [Finite ι] [CharP K 2] [IsAlgClosed K] :
    Module.Finite (J.coordinateMap k).range
      (SectionAlgebra ((J.reduced.coordinates k).hyperplane (J.cover k))) := by
  rw [J.coordinate_range]
  exact (J.reduced.coordinates k).finite_over_coordinates (J.cover k) (J.overlaps k)

end ProjectiveSpace
end ProjBridge
end
