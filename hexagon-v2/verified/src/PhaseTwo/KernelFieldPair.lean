import PhaseTwo.KernelFieldOperator

/-! # Rationally paired points and the kernel condition over the ground field -/
namespace PhaseTwo.KernelField
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 760000

open HeightConjugate LineField CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.TheoremD
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
    (L : Type) [Field L] [Algebra K L] [CharP L 2]

abbrev Invol (G : AffineGroup K A) := {g : G.Point K // g^2 = 1}

def Pair (red : G.Reductive) (x : Null G) (y : Invol G) : Prop :=
  SquarePair.Paired red (atNull x) (involutionEval y.val y.property)

def Fixes (x : Null G) (y : Invol G) : Prop :=
  ∀ v : G.lie, G.model.ad x.val v = 0 → localAd y.val v = v

def extendGroup (y : Invol G) : Invol (G.extendField L) :=
  ⟨extendPoint L y.val,by
    rw [extendPoint,base,← map_pow,← map_pow,y.property,map_one,map_one]⟩

omit [CharP L 2] [CharP K 2] [Algebra.FiniteType K A] in
theorem extendGroup_eval (y : Invol G) (a : A) :
    (extendGroup L y).val.eval (1 ⊗ₜ[K] a) = algebraMap K L (y.val.eval a) := by
  rw [← G.restrictPoint_eval]
  exact congrArg (fun p : G.Point L => p.eval a) (extendPoint_eq L y.val)

omit [CharP L 2] [CharP K 2] [Algebra.FiniteType K A] in
theorem extendGroup_apply (y : Invol G) (b : G.Involutions) :
    involutionEval (extendGroup L y).val (extendGroup L y).property (G.scalarI L b) =
      algebraMap K L (involutionEval y.val y.property b) := by
  obtain ⟨a,rfl⟩ := Inversion.restrict_surjective G.σ b
  rw [G.scalarI_restrict,involutionEval_restrict,involutionEval_restrict,Scalar.incl_apply,extendGroup_eval]

variable (red : G.Reductive) (x : Null G) (y : Invol G)

theorem pair_extend :
    Pair (red.extendField L) (extendNull red L x) (extendGroup L y) ↔ Pair red x y := by
  obtain ⟨hc,hi⟩ := Geometric.reductions (R := L) red
  unfold Pair
  rw [SquarePair.paired_base red L]
  have h₁ : (G.scalarCone_extends L red.smooth).point (atNull (extendNull red L x)) =
      (Algebra.ofId K L).comp (atNull x) := AlgHom.ext (extendNull_apply red L x)
  have h₂ : (G.scalarI_extends L).point
      (involutionEval (extendGroup L y).val (extendGroup L y).property) =
      (Algebra.ofId K L).comp (involutionEval y.val y.property) :=
    AlgHom.ext (extendGroup_apply L y)
  rw [h₁,h₂]
  exact ⟨fun h a => (algebraMap K L).injective (h a),fun h => h.map _⟩

omit [CharP L 2] in
theorem fixes_iff_le : Fixes x y ↔ (G.model.ad x.val).ker ≤ (diffOp y.val).ker :=
  ⟨fun h v hv => (Rep.mem_diff_kernel _ _).mpr (h v hv),
    fun h _ hv => (Rep.mem_diff_kernel _ _).mp (h hv)⟩

theorem fixes_extend :
    Fixes (extendNull red L x) (extendGroup L y) ↔ Fixes x y := by
  rw [fixes_iff_le,fixes_iff_le,vector_null]
  exact operator_iff L x.val y.val

omit [CharP L 2] in
theorem pair_closed [IsAlgClosed K] : Pair red x y ↔ expPoint red x = y := by
  rw [← exp_closed,exp_iff]
  rfl

omit [CharP L 2] in
theorem fixes_closed [IsAlgClosed K] (hp : Pair red x y) : Fixes x y ↔ FixesKernelAt red x := by
  rw [← (pair_closed red x y).mp hp]
  rfl

end
end PhaseTwo.KernelField
