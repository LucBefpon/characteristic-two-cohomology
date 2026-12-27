import CharTwo.VertexCanonicalComparison
import CharTwo.VertexRationalMaps

/-!
# Scheme invariance of the canonical generator

The canonical generator on the original cup ring is fixed by the full
coaction. All the degreewise identifications are equivariant after
extension of scalars. This is a statement about the same generator
in every test algebra.
-/
namespace CharTwo.AffineGroup
open scoped TensorProduct
open Canonical
noncomputable section
set_option autoImplicit false
variable {K A M S : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup M] [Module K M]
    [CommRing S] [Algebra K S] {G : AffineGroup K A}

namespace Representation
variable (V : G.Representation M) (x : M)

theorem fixed_points (hd : G.separating) :
    V.coact x = x ⊗ₜ[K] (1 : A) ↔ ∀ g, V.onPoints g x = x := by
  have unit (g : G.Point K) :
      Bar.FiniteGroup.slice g.eval.toLinearMap (x ⊗ₜ[K] (1 : A)) = x := by
    rw [Bar.FiniteGroup.slice_simple,AlgHom.toLinearMap_apply,map_one,one_smul]
  constructor
  · intro h g
    change Bar.FiniteGroup.slice g.eval.toLinearMap (V.coact x) = x
    rw [h,unit]
  intro h
  exact hd.tensor fun g => (h g).trans (unit g).symm

theorem fixed_test :
    V.coact x = x ⊗ₜ[K] (1 : A) ↔
      ∀ (S : Type) [CommRing S] [Algebra K S] (g : G.Point S) (s : S),
        V.onTest S g (s ⊗ₜ[K] x) = s ⊗ₜ[K] x := by
  constructor
  · intro h S _ _ g s
    rw [onTest_tmul,h,specialize_tmul,AlgHom.toLinearMap_apply,map_one,
      TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  intro h
  have e := h A G.generic 1
  rw [onTest_tmul,one_smul] at e
  have ht (t : M ⊗[K] A) :
      specialize G.generic.eval.toLinearMap t = TensorProduct.comm K M A t := by
    induction t using TensorProduct.inductionOn with
    | add t r ht hr => rw [map_add,ht,hr,map_add]
    | tmul m a => rfl
  rw [ht] at e
  exact (TensorProduct.comm K M A).injective e

end Representation

namespace CanonicalShift
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] {D : ℕ}
    (h : G.CanonicalShift D) (s : G.Smooth)

def rep (j : ℤ) : G.Representation (Omega G.cupGrading D j) :=
  (h.unique_rational s j).2.choose

theorem rep_points (j : ℤ) (g : G.Point K) (x : Omega G.cupGrading D j) :
    (h.rep s j).onPoints g x = G.cupAction_graded.omegaAction D j g x :=
  (h.unique_rational s j).2.choose_spec.1 g x

theorem test :
    ∃ (w : Omega G.cupGrading D D) (hw : Generates w),
      (h.rep s D).coact w = w ⊗ₜ[K] (1 : A) ∧
      (∀ (S : Type) [CommRing S] [Algebra K S] (g : G.Point S) (c : S),
        (h.rep s D).onTest S g (c ⊗ₜ[K] w) = c ⊗ₜ[K] w) ∧
      ∀ i : ℤ, Module.Finite K (Omega G.cupGrading D (i+D)) ∧
        Representation.TestMap (h.rep s (i+D)) G.cupAction.rep
          ((G.cupGrading.space i).subtype.comp (hw.equiv i).symm.toLinearMap) := by
  let w := (h.rational s).choose
  let hw := (h.rational s).choose_spec.choose
  have hg := (h.rational s).choose_spec.choose_spec.1
  have hY := (h.rational s).choose_spec.choose_spec.2
  have he := (Representation.fixed_points (h.rep s D) w (G.separating_of_smooth s)).mpr
    (fun g => (h.rep_points s D g w).trans (hg g))
  refine ⟨w,hw,he,(Representation.fixed_test _ _).mp he,fun i => ?_⟩
  let V := (hY i).2.choose
  have hV := (hY i).2.choose_spec.1
  have hp := (hY i).2.choose_spec.2
  have eq : V = h.rep s (i+D) := (h.unique_rational s _).2.choose_spec.2 V hV
  refine ⟨(hY i).1,(Representation.intertwines_test _ _ _).mp ?_⟩
  rw [←eq]
  exact hp

end CanonicalShift
end
end CharTwo.AffineGroup
