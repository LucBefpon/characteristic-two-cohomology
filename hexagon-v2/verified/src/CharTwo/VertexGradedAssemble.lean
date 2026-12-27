import CharTwo.VertexGradedInjectivity
import CharTwo.VertexFree

/-!
# Linear maps out of an internally graded algebra

Assemble an arbitrary family of linear maps on the homogeneous pieces.
Only the argument of the assembled map has finite support.
-/

noncomputable section
namespace CharTwo.Canonical
set_option autoImplicit false

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]

abbrev Internal (U : IndexedAlgebra K R ℤ) :=
  Vertex.Regular.Grading (algebraMap K R) (fun j x => x ∈ U.space j)

namespace Internal

variable {U : IndexedAlgebra K R ℤ} (G : Internal U)
    {E : Type} [AddCommGroup E] [Module K E]

def projection (i : ℤ) : R →ₗ[K] U.space i where
  toFun x := ⟨G.proj i x,G.homogeneous i x⟩
  map_add' x y := Subtype.ext (map_add _ x y)
  map_smul' c x := Subtype.ext (G.smul c i x)

def indices (x : R) : Finset ℤ := (G.decompose x).choose

theorem absent {x : R} {i : ℤ} (hi : i ∉ G.indices x) : G.projection i x = 0 := by
  apply Subtype.ext
  change G.proj i x = 0
  have e : ∑ j ∈ G.indices x, G.proj j x = x := (G.decompose x).choose_spec
  rw [←e,map_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [G.on_pure (G.homogeneous j x),ite_eq_right (by intro h; exact hi (h ▸ hj))]

variable (f : ∀ i, U.space i →ₗ[K] E)

def value (x : R) := ∑ i ∈ G.indices x, f i (G.projection i x)

theorem value_eq {x : R} {S : Finset ℤ} (h : G.indices x ⊆ S) :
    G.value f x = ∑ i ∈ S, f i (G.projection i x) :=
  Finset.sum_subset h fun i _ hi => by rw [G.absent hi,map_zero]

def assemble : R →ₗ[K] E where
  toFun := G.value f
  map_add' x y := by
    let S := (G.indices x ∪ G.indices y) ∪ G.indices (x+y)
    rw [G.value_eq f (show G.indices x ⊆ S from
      Finset.subset_union_left.trans Finset.subset_union_left),
      G.value_eq f (show G.indices y ⊆ S from Finset.subset_union_right.trans Finset.subset_union_left),
      G.value_eq f (show G.indices (x+y) ⊆ S from Finset.subset_union_right)]
    simp only [map_add,Finset.sum_add_distrib]
  map_smul' c x := by
    let S := G.indices x ∪ G.indices (c • x)
    rw [G.value_eq f (show G.indices x ⊆ S from Finset.subset_union_left),
      G.value_eq f (show G.indices (c • x) ⊆ S from Finset.subset_union_right)]
    simp only [map_smul,Finset.smul_sum,RingHom.id_apply]

theorem assemble_apply {i : ℤ} (a : U.space i) : G.assemble f a.val = f i a := by
  change G.value f a.val = _
  rw [G.value_eq f (Finset.subset_insert i (G.indices a.val)),
    Finset.sum_eq_single_of_mem i (Finset.mem_insert_self _ _)]
  · exact congrArg (f i) (Subtype.ext (G.fixed a.property))
  intro j _ hj
  have e : G.projection j a.val = 0 := by
    apply Subtype.ext
    exact (G.on_pure a.property j).trans (ite_eq_right hj)
  rw [e,map_zero]

include G in
theorem linear_ext {u v : R →ₗ[K] E}
    (h : ∀ (i : ℤ) (a : U.space i), u a.val = v a.val) : u = v := by
  apply LinearMap.ext
  intro x
  obtain ⟨S,hS⟩ := G.decompose x
  rw [←hS,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => h i (G.projection i x)

include G in
theorem coind_ext {n : ℕ} {x y : I K R (n+1)}
    (h : ∀ (i : ℤ) (a : U.space i), atArg K R n x a.val = atArg K R n y a.val) : x = y :=
  Canonical.ext _ _ _ (LinearMap.congr_fun (G.linear_ext h))

end Internal
end CharTwo.Canonical
