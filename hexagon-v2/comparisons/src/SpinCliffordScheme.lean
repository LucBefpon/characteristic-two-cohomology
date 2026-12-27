import SpinCliffordComparison
import CharTwo.GroupReconstruction

/-!
# The represented Clifford source and the uniquely determined morphism by conjugation
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Clifford
noncomputable section
open SO (Space Index End form Tail)
open Minors (Letter e f)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
open CharTwo CharTwo.AffineGroup
variable {n : ℕ} {alt : Bool} {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A}

variable [CharP K 2]

def readSpin (Q : (spinFunctor K n alt).Coordinates A) (x : Q.groupScheme.Point R) :
    Spin n alt R := Q.chart R x.eval

/-- This characterizes a morphism from the represented Clifford group
solely by conjugation on the canonical vector submodule. -/
def Conjugation (Q : (spinFunctor K n alt).Coordinates A)
    (p : Q.groupScheme.Hom (special K n alt)) : Prop :=
  ∀ {T : Type} [CommRing T] [Algebra K T] (x : Q.groupScheme.Point T) (v : Space n alt T),
    (readSpin Q x).val * ι v * reversal (readSpin Q x).val =
      ι ((toMatrix (p.point x)).mulVec v)

theorem Conjugation.unique {Q : (spinFunctor K n alt).Coordinates A}
    {p q : Q.groupScheme.Hom (special K n alt)} (hp : Conjugation Q p) (hq : Conjugation Q q) :
    p = q := by
  apply Hom.generic_ext
  apply toMatrix_injective
  rcases subsingleton_or_nontrivial A with h|h
  · exact Subsingleton.elim _ _
  let := charP_of_injective_algebraMap (algebraMap K A).injective 2
  apply Matrix.mulVec_injective
  funext v
  exact ι_injective ((hp _ v).symm.trans (hq _ v))

namespace Identification
variable {π : G.Hom (special K n alt)} {a : Axis π} (e : Identification a)

/-- Reconstruction recovers the Hopf operations on the nose. -/
theorem recovered : e.coordinates.groupScheme = G :=
  (GroupFunctor.Coordinates.Realizes.unique (P := e.coordinates) (G := G)
    (fun T _ _ x y => map_mul (e.equiv T) x y)).symm

def represented : e.coordinates.groupScheme.Hom (special K n alt) := π.comp e.iso.hom

theorem represented_pull : e.represented.pull = π.pull := rfl

theorem conjugates : Conjugation e.coordinates e.represented :=
  fun x v => e.action (e.iso.hom.point x) v

theorem canonical : ∃! p, Conjugation e.coordinates p :=
  ⟨_,e.conjugates,fun _ h => h.unique e.conjugates⟩

theorem represented_kernel (x : e.coordinates.groupScheme.Point R) :
    e.represented.point x = 1 ↔
    ∃ r : R, r^2 = 1 ∧ (readSpin e.coordinates x).val = algebraMap R (algebra n alt R) r := by
  have h := e.kernel (e.equiv R (e.iso.hom.point x))
  rw [e.vector_equiv] at h
  exact h

theorem property (P : ∀ (H : AffineGroup K A), H.Hom (special K n alt) → Prop)
    (hp : P G π) : P e.coordinates.groupScheme e.represented := by
  have h (H : AffineGroup K A) (p : H.Hom (special K n alt)) (hG : H = G)
      (he : p.pull = π.pull) : P H p := by
    subst H
    rw [Hom.ext he]
    exact hp
  exact h _ _ e.recovered e.represented_pull

/-- Multiplication by a scalar describes the whole scheme fibre on all tests. -/
theorem vector_fiber (x y : Spin n alt R) :
    e.vector y = e.vector x ↔ ∃! t : R, t^2 = 1 ∧ y.val = t • x.val := by
  rw [← mul_inv_eq_one,← map_inv,← map_mul,e.kernel]
  have hh (t : R) : (y * x⁻¹).val = algebraMap R (algebra n alt R) t ↔ y.val = t • x.val := by
    change y.val * reversal x.val = _ ↔ _
    rw [Algebra.algebraMap_eq_smul_one]
    constructor
    · intro h
      have k := congrArg (· * x.val) h
      rwa [mul_assoc,x.property.left,mul_one,smul_mul_assoc,one_mul] at k
    intro h
    rw [h,smul_mul_assoc,x.property.right]
  simp only [hh]
  constructor
  · rintro ⟨t,ht,he⟩
    refine ⟨t,⟨ht,he⟩,?_⟩
    rintro s ⟨_,hs⟩
    have h := ((hh s).mpr hs).symm.trans ((hh t).mpr he)
    apply scalar_injective n R
    have hu : algebraMap R (Blocks n R) s = algebraMap R (Blocks n R) t := congrArg Subtype.val h
    rw [← diag.commutes,← diag.commutes,diag_injective.eq_iff,
      Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one] at hu
    exact hu
  exact ExistsUnique.exists

variable [IsAlgClosed K]

theorem vector_not_onto (hn : 0 < n) (hs : (special K n alt).Smooth) (hf : Full K n alt) :
    ¬Function.Surjective (e.vector (R := DualRing K)) := by
  intro h
  obtain ⟨g,hg⟩ := special_obstruction hn hs hf
  obtain ⟨z,rfl⟩ := h g
  let := dual_char K
  obtain ⟨k,hk,_⟩ := vector_exists z
  have he : k = toMatrix (e.vector z) := by
    apply Matrix.mulVec_injective
    funext v
    apply ι_injective
    rw [← e.vector_action]
    exact ((acts_iff (coord_diag z) v _).mpr (hk.conjugate v)).symm
  rw [he] at hk
  exact hg _ hk

#print axioms recovered
#print axioms canonical
#print axioms represented_kernel
#print axioms vector_fiber
#print axioms vector_not_onto

end Identification

end
end PhaseTwo.ManuscriptLate.SpinComparison.Clifford
