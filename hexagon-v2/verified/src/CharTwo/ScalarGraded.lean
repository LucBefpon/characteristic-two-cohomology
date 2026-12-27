import CharTwo.ScalarTate
import CharTwo.SymbolLinear

/-!
# Scalar extension on associated graded rings

A filtered algebra map inducing a scalar extension on the algebra and
carrying every filtration ideal to its extension induces scalar extension
on the whole associated graded algebra. The proof uses coefficient
extraction on each homogeneous piece and requires no finiteness condition.
-/
namespace CharTwo
open Symbol
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

namespace Scalar
variable {K L A B : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra L B]
    {W : ℕ → Ideal A} [Filtration W] {V : ℕ → Ideal B} [Filtration V]
    (i : A →+* B) (hv : ∀ n, (W n).map i = V n)

omit [Filtration W] [Filtration V] in
include hv in
theorem filtered (n : ℕ) (a : A) (ha : a ∈ W n) : i a ∈ V n := by
  rw [← hv]
  exact Ideal.mem_map_of_mem _ ha

def graded : Gr W →+* Gr V := mapGr i (filtered i hv)

theorem graded_term {n : ℕ} {a : A} (ha : a ∈ W n) :
    graded i hv (term W n a ha) = term V n (i a) (filtered i hv n a ha) :=
  mapGr_term i _ ha

theorem graded_proj (q : ℕ) (x : Gr W) :
    proj V q (graded i hv x) = graded i hv (proj W q x) := by
  induction x using gr_induction W with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | hom n a ha =>
    rw [graded_term,proj_term,proj_term]
    split
    · exact (graded_term _ _ ha).symm
    · rw [map_zero]

variable {ι : Type} (s : Finset ι) (u : ι → L) (v : ι → B) {n : ℕ} (hm : ∀ k, v k ∈ V n)

omit [Filtration V] in
include hm in
theorem weighted_mem : ∑ k ∈ s, u k • v k ∈ V n := by
  refine Ideal.sum_mem _ fun k _ => ?_
  rw [Algebra.smul_def]
  exact (V n).mul_mem_left _ (hm k)

theorem weighted_term : ∑ k ∈ s, u k • term V n (v k) (hm k) =
    term V n (∑ k ∈ s, u k • v k) (weighted_mem s u v hm) := by
  let M := (V n).restrictScalars L
  let f := M.subtype
  let g := initialLinear (W := V) f n (fun x => x.property)
  let w : ι → M := fun k => ⟨v k,hm k⟩
  change ∑ k ∈ s, u k • g (w k) = _
  have e : g (∑ k ∈ s, u k • w k) = ∑ k ∈ s, u k • g (w k) := by
    simp only [map_sum,map_smul]
  rw [← e]
  apply term_congr V
  simp only [map_sum,map_smul]
  rfl

variable {i}
namespace Extends
variable (h : Extends K L i)

include h in
theorem graded : Extends K L (Scalar.graded i hv) := by
  apply recognize
  · intro c
    rw [gr_algebraMap,gr_algebraMap,graded_term]
    exact term_congr _ (h.scalar c)
  · intro y
    induction y using gr_induction V with
    | zero => exact Submodule.zero_mem _
    | add x y hx hy => exact Submodule.add_mem _ hx hy
    | hom n b hb =>
      obtain ⟨s,hs⟩ := h.expand b
      let w := fun k => h.part ((basis K L).coord k) b
      have hw : ∀ k, w k ∈ W n := fun k => h.part_mem _ (by rwa [hv])
      have ht : ∑ k ∈ s, basis K L k • Scalar.graded i hv (term W n (w k) (hw k)) =
          term V n b hb := by
        simp only [graded_term]
        rw [weighted_term]
        exact term_congr _ hs
      rw [← ht]
      exact Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)
  intro s w hz j hj
  apply gr_ext_zero W
  intro n
  choose a ha he using fun k =>
    (mem_homogeneous W (q := n) (x := proj W n (w k))).mp ⟨w k,rfl⟩
  have hp := congrArg (projectionLinear L V n) hz
  rw [map_sum,map_zero] at hp
  have hq : ∑ k ∈ s, basis K L k • term V n (i (a k)) (filtered i hv n _ (ha k)) = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) hp
    rw [map_smul]
    change _ = _ • proj V n _
    rw [graded_proj,← he,graded_term]
  rw [weighted_term,term_eq_zero_iff,← hv] at hq
  have hm := h.part_mem ((basis K L).coord j) hq
  rw [h.part_sum s a hj] at hm
  rwa [← he,term_eq_zero_iff]

end Extends
end Scalar

namespace AffineGroup
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] (G : AffineGroup K A)
    (L : Type) [Field L] [Algebra K L]

def scalarAdic : G.Adic →+* (G.extendField L).Adic :=
  Scalar.graded (W := adic G.m) (V := adic (G.extendField L).m) (Scalar.incl K L A)
    (G.extendField_pow L)

theorem scalarAdic_extends : Scalar.Extends K L (G.scalarAdic L) :=
  (Scalar.Extends.original K L A).graded (W := adic G.m) (V := adic (G.extendField L).m)
    (G.extendField_pow L)

def scalarGrT : G.GrT →+* (G.extendField L).GrT := Scalar.graded (G.scalarT L) (G.scalarT_F L)

theorem scalarGrT_extends : Scalar.Extends K L (G.scalarGrT L) :=
  (G.scalarT_extends L).graded (G.scalarT_F L)

def extendGrT : L ⊗[K] G.GrT ≃ₐ[L] (G.extendField L).GrT := (G.scalarGrT_extends L).equiv

end AffineGroup
end
end CharTwo
