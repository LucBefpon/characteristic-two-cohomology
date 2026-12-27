import CharTwo.BarNerveDegreeAction
import CharTwo.BarNerveDerived

/-!
# Single-degree regular cohomology and derived self-Ext
The source is the ordinary quotient for the first kernel on the
indicated power. The map is computed on cocycles, preserves cup in
all nonnegative degrees and intertwines rational conjugation and
pullback along group homomorphisms.
-/
namespace CharTwo.AffineGroup
noncomputable section
open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight productMap productMap_apply_tmul)
open Bar.Nerve
variable {K A R S T : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
  (G : AffineGroup K A)

variable [Algebra.FiniteType K A]
attribute [local instance] finite_first

open Bar.FiniteGroup Bar.Nerve.Degree
variable {n m : ℕ}
set_option maxHeartbeats 500000


/-- Identification of the degree-n quotient with degree-n self-Ext. -/
def nerveExt (n : ℕ) : G.NerveH n ≃ₗ[K] G.FirstExtq n :=
  (gradeEquiv G.firstGroup n).trans
    (G.regularExt.toLinearEquiv.ofSubmodules _ _ (G.firstDegree_map n))

theorem nerveExt_val (x : G.NerveH n) :
    (G.nerveExt n x).val = G.regularExt (total G.firstGroup n x) := rfl

theorem nerveExt_class (z : closed G.firstGroup n) :
    (G.nerveExt n (classMap G.firstGroup n z)).val =
      G.barExt (Bar.cls K G.Aug (G.nerveRestrict (cycle G.firstGroup n z))) := by
  rw [nerveExt_val, total_class]
  exact G.regularExt_class _

theorem nerveExt_cup (x : G.NerveH n) (y : G.NerveH m) :
    (G.nerveExt (n+m) (cupClasses x y)).val = (G.nerveExt n x).val * (G.nerveExt m y).val := by
  exact (congrArg G.regularExt (total_cup x y)).trans (map_mul G.regularExt _ _)

theorem nerveExt_blocks (z : closed G.firstGroup n) (w : closed G.firstGroup m) :
    (G.nerveExt (n+m) (classMap G.firstGroup (n+m) (closedBlocks z w))).val =
      (G.nerveExt n (classMap G.firstGroup n z)).val *
        (G.nerveExt m (classMap G.firstGroup m w)).val := by
  rw [← cupClasses_class]
  exact G.nerveExt_cup _ _

theorem nerveExt_action (u : G.Dual) (x : G.NerveH n) :
    (G.nerveExt n ((G.nerveHRep n).action u x)).val =
      G.extAction.rep.action u (G.nerveExt n x).val := by
  rw [nerveExt_val, nerveExt_val, nerveHRep_action, regularExt_action]

theorem nerveExt_intertwines (n : ℕ) :
    (G.nerveHRep n).Intertwines G.extAction.rep
      ((G.FirstExtq n).subtype.comp (G.nerveExt n).toLinearMap) :=
  (intertwines_all _ _ _).mpr fun u x => (G.nerveExt_action u x).symm

/-- Exact equality of derived classes can be tested on a single
primitive on the preceding power. -/
theorem nerveExt_equal {z w : closed G.firstGroup (n+1)} :
    G.nerveExt (n+1) (classMap G.firstGroup (n+1) z) =
      G.nerveExt (n+1) (classMap G.firstGroup (n+1) w) ↔
    ∃ a, coboundary G.firstGroup n a = z.val - w.val := by
  rw [(G.nerveExt _).injective.eq_iff, classMap_eq, exactSpace_succ]
  rfl

theorem nerveExt_normalized (x : G.FirstExtq n) :
    ∃ z : closed G.firstGroup n, z.val ∈ normalized G.firstGroup n ∧
      G.nerveExt n (classMap G.firstGroup n z) = x := by
  obtain ⟨y,rfl⟩ := (G.nerveExt n).surjective x
  obtain ⟨z,hz,rfl⟩ := normalized_onto y
  exact ⟨z,hz,rfl⟩

namespace Hom
variable {G} {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
  {J : AffineGroup K B} (φ : G.Hom J)

theorem nerveExt_pull (x : J.NerveH n) :
    (G.nerveExt n (pullClasses φ.first x)).val = φ.pullExt (J.nerveExt n x).val := by
  rw [nerveExt_val, total_pull, nerveExt_val]
  exact φ.regularExt_pull _

theorem nerveExt_pull_class (z : closed J.firstGroup n) :
    (G.nerveExt n (classMap G.firstGroup n (pullClosed φ.first z))).val =
      φ.pullExt (J.nerveExt n (classMap J.firstGroup n z)).val := by
  rw [← pullClasses_class, φ.nerveExt_pull]

end Hom


end
end CharTwo.AffineGroup
