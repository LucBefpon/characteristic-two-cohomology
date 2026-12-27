import CharTwo.BarNerveComparison

/-! Restriction is precomposition in every group argument, naturally in the test algebra. -/
namespace CharTwo.Bar.Nerve
noncomputable section
open scoped TensorProduct
open AffineGroup
open Algebra.TensorProduct (includeLeft includeRight productMap productMap_apply_tmul)
variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] {G : AffineGroup K A}
open Cochain
variable [Module.Finite K A]

variable {B : Type} [CommRing B] [Algebra K B] [Module.Finite K B] {J : AffineGroup K B}
  (φ : G.Hom J)

theorem value_pull (f : Cochain K J.Dual) (l : List (G.Point R)) :
    value l (pull φ.dual f) = value (l.map φ.point) f := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    have h : ∀ b, (φ.point x).eval b =
        ∑ i, x.eval (bvec K A i) * algebraMap K R ((φ.dual (functional G i)).lin b) :=
      fun b => point_expand x (φ.pull b)
    rw [value_cons, List.map_cons, value_split _ _ _ h]
    exact Finset.sum_congr rfl fun _ _ => by rw [shift_pull, ih]

namespace Regular

/-- The ordinary restriction on the full complex for a morphism of
finite affine group schemes. -/
def pullback : Regular J →ₐ[K] Regular G :=
  ((functions G).toAlgHom.comp (pull φ.dual)).comp (functions J).symm.toAlgHom

theorem pullback_apply (f : Regular J) :
    pullback φ f = functions G (pull φ.dual ((functions J).symm f)) := rfl

@[simp] theorem pullback_functions (f : Cochain K J.Dual) :
    pullback φ (functions J f) = functions G (pull φ.dual f) := by
  rw [pullback_apply, AlgEquiv.symm_apply_apply]

theorem eval_pullback (f : Regular J) (l : List (G.Point R)) :
    (pullback φ f).eval l = f.eval (l.map φ.point) := by
  obtain ⟨z,rfl⟩ := (functions J).surjective f
  rw [pullback_functions, eval_functions, value_pull, eval_functions]

theorem pullback_degree {f : Regular J} {n : ℕ} (h : f.Homogeneous n) :
    (pullback φ f).Homogeneous n := by
  rw [homogeneous_iff]
  intro R _ _ l hl
  rw [eval_pullback]
  exact (homogeneous_iff _ _).mp h _ (by simpa using hl)

theorem pullback_normal {f : Regular J} (h : f.Normalized) :
    (pullback φ f).Normalized := by
  intro R _ _ l r
  rw [eval_pullback, List.map_append, List.map_cons, map_one]
  exact h _ _

theorem pullback_d (f : Regular J) : pullback φ (d J f) = d G (pullback φ f) := by
  obtain ⟨z,rfl⟩ := (functions J).surjective f
  rw [d, d, differential_e, pullback_functions, pullback_functions, differential_e,
    pull_delta φ.dual φ.dual_aug]

theorem pullback_hom (f : Regular J) :
    pullback φ (regularHom J f) = regularHom G (pullback φ f) := by
  obtain ⟨z,rfl⟩ := (functions J).surjective f
  rw [regularHom_functions, pullback_functions, pullback_functions, regularHom_functions,
    pull_hom φ.dual φ.dual_aug]

def idealMap : IdealSpace G →ₙₐ[K] IdealSpace J := augmentationMap φ.dual φ.dual_aug

theorem pullback_realize (f : BarSpace J) :
    pullback φ (realizeBar J f) = realizeBar G (cochainMap (idealMap φ) f) := by
  rw [realizeBar_eq, pullback_functions, pull_inc φ.dual φ.dual_aug]
  rfl

theorem distributions_pullback (f : Regular J) :
    distributions G (pullback φ f) = cochainMap (idealMap φ) (distributions J f) := by
  rw [distributions_eq, pullback_apply, AlgEquiv.symm_apply_apply, res_pull φ.dual φ.dual_aug]
  rfl

theorem eval_restricted (f : BarSpace J) (l : List (G.Point R)) :
    (realizeBar G (cochainMap (idealMap φ) f)).eval l =
      (realizeBar J f).eval (l.map φ.point) := by
  rw [← pullback_realize, eval_pullback]

variable [CharP K 2]

def restriction : H J →ₐ[K] H G :=
  pullH φ.dual φ.dual_aug (functions G) (functions J)

theorem restriction_degree {n : ℕ} {x : H J} (hx : x ∈ grade J n) :
    restriction φ x ∈ grade G n := pullH_degree _ _ _ _ hx

theorem restriction_class (z : Cycles J) :
    restriction φ (classOf J z) = classOf G
      ⟨pullback φ z.val, (pullCycles φ.dual φ.dual_aug (functions G) (functions J) z).prop⟩ := rfl

theorem cohomology_natural (x : H J) :
    cohomology G (restriction φ x) = Bar.map (idealMap φ) (cohomology J x) :=
  comparison_natural φ.dual φ.dual_aug _ _ _

end Regular

end
end CharTwo.Bar.Nerve
