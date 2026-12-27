import CharTwo.VertexGeneration
import CharTwo.VertexTransferFinite
import CharTwo.VertexDeformation

/-!
# Lifting a weighted free presentation of the associated graded ring

Choose one nonzero specialization where all words up to the finite
spanning test are independent. By comparison of homogeneous dimensions
this gives spanning in those degrees and hence spanning in all degrees.
A second dimension comparison proves independence in every degree.
The resulting homogeneous parameters in R need not have pure height.
-/

noncomputable section
namespace CharTwo.Vertex.Transfer.Split

open Free Regular
set_option autoImplicit false

variable {σ B K C R : Type} [Field K] [CommRing C] [CommRing R]
    [Algebra K C] [Algebra K R] {HC : ℤ → C → Prop} {HR : ℤ → R → Prop}
    (A : Split K HC HR) [Fintype σ] [Fintype B]
    {d : ℕ} {w : B → ℕ} {r : σ → C} {g : B → C}

omit [Fintype B] in
theorem lift_spans (P : Presentation K HC d w r g) :
    Submodule.span K (Set.range (A.lift.toLinearMap ∘ word r g)) = ⊤ := by
  rw [Set.range_comp,← Submodule.map_span,P.spanning,Submodule.map_top,LinearEquiv.range]

variable [Infinite K]

include A in
/-- Transfer both the polynomial basis and its exact internal degrees
without a purity restriction on the parameters in C. -/
theorem presentation (G : Grading (algebraMap K C) HC) (L : Grading (algebraMap K R) HR)
    (P : Presentation K HC d w r g) :
    ∃ (a : σ → R) (b : B → R), Presentation K HR d w a b := by
  let := A.finiteType P
  let f := weight (σ := σ) d w
  let v := A.lift.toLinearMap ∘ word r g
  have hv (i) : HR (f i) (v i) := (A.graded _ _).mpr (P.term G i)
  have hi : LinearIndependent K v :=
    P.independent.map' A.lift.toLinearMap (LinearMap.ker_eq_bot.mpr A.lift.injective)
  have hs : Submodule.span K (Set.range v) = ⊤ := A.lift_spans P
  obtain ⟨N,hN⟩ := spanning_test (σ := σ) L w
  let : Finite (Slice f N) := finite_slice P.pos w N
  let := Fintype.ofFinite (Slice f N)
  obtain ⟨t,ht,hj⟩ := A.specialize (Subtype.val : Slice f N → Key σ B)
    (P.independent.comp _ Subtype.val_injective)
  let a := A.fiber ht ∘ r
  let b := A.fiber ht ∘ g
  have ha (i) : HR d (a i) := (A.fiber_graded G ht _ _).mpr (P.parameter i)
  have hb (j) : HR (w j) (b j) := (A.fiber_graded G ht _ _).mpr (P.generator j)
  have hu (k) : HR (f k) (word a b k) := word_grade L ha hb k
  have he : space K f N (word a b) = space K f N v := space_eq L hu hv hs hi hj
  have hspan : words K a b = ⊤ := by
    apply hN a b hb
    intro q x hx hq
    apply space_subset K f N (word a b)
    rw [he]
    exact pure_mem_space L hv hs hx hq
  exact ⟨a,b,P.pos,P.bound,ha,hb,
    independent_of_spanning L (finite_slice P.pos w) hu hv hs hi hspan,hspan⟩

end CharTwo.Vertex.Transfer.Split
