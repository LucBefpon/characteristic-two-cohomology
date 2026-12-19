import CharTwo.VertexMatrixConeLinear
import CharTwo.Contraction

/-!
# Matrix entries of points and distributions

The matrix of a distribution with values in a test algebra has the
matrix coefficients of the given comodule as coordinates. Comultiplication
gives ordinary matrix multiplication, including on nonreduced algebras.
-/
namespace CharTwo.AffineGroup.Representation
open scoped TensorProduct
open Bar.FiniteGroup
noncomputable section
set_option autoImplicit false

variable {K A M S T ι : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} (V : G.Representation M) (b : Module.Basis ι K M)

def entry (i j : ι) : A := V.coeff (b.coord i) (b j)

def matrixOf : (A →ₗ[K] S) →ₗ[K] Matrix ι ι S where
  toFun v := Matrix.of fun i j => v (V.entry b i j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem matrixOf_apply (v : A →ₗ[K] S) (i j : ι) :
    V.matrixOf b v i j = v (V.entry b i j) := rfl

theorem matrixOf_comp (f : S →ₗ[K] T) (v : A →ₗ[K] S) :
    V.matrixOf b (f.comp v) = (V.matrixOf b v).map f := rfl

variable [Fintype ι]

theorem coact_basis (j : ι) :
    V.coact (b j) = ∑ i, b i ⊗ₜ[K] V.entry b i j := by
  apply slice_ext_right
  intro u
  let v := Dual.ofLin G u
  change V.action v (b j) = _
  rw [map_sum]
  refine (b.sum_repr _).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [Bar.FiniteGroup.slice_simple]
  exact congrArg (· • b i) (V.coeff_eval (b.coord i) v (b j)).symm

theorem entry_comul (i j : ι) :
    G.Δ (V.entry b i j) = ∑ k, V.entry b i k ⊗ₜ[K] V.entry b k j := by
  change G.Δ (V.coeff (b.coord i) (b j)) = _
  rw [V.coeff_comul,V.coact_basis b,map_sum]
  exact Finset.sum_congr rfl fun k _ => LinearMap.rTensor_tmul _ _ _ _

theorem matrixOf_conv (v w : A →ₗ[K] S) :
    V.matrixOf b (G.conv v w) = V.matrixOf b v * V.matrixOf b w := by
  apply Matrix.ext
  intro i j
  simp only [matrixOf_apply,conv_apply,entry_comul,map_sum,pair_tmul,Matrix.mul_apply]

theorem matrixOf_adj (g : G.Point S) (v : A →ₗ[K] S) :
    V.matrixOf b (G.adj g v) =
      V.matrixOf b (g⁻¹).eval.toLinearMap * V.matrixOf b v * V.matrixOf b g.eval.toLinearMap := by
  rw [adj,matrixOf_conv,matrixOf_conv]

variable [DecidableEq ι]

omit [Fintype ι] in
theorem entry_counit (i j : ι) : G.ε (V.entry b i j) = (1 : Matrix ι ι K) i j := by
  simp only [entry,coeff_counit,Module.Basis.coord_apply,Module.Basis.repr_self,
    Finsupp.single_apply,Matrix.one_apply,eq_comm]

omit [Fintype ι] in
theorem matrixOf_one :
    V.matrixOf b (1 : G.Point S).eval.toLinearMap = 1 := by
  apply Matrix.ext
  intro i j
  rw [matrixOf_apply,AlgHom.toLinearMap_apply,Point.one_eval,V.entry_counit b]
  simp only [Matrix.one_apply,apply_ite (algebraMap K S),map_one,map_zero]

def pointMatrix (S : Type) [CommRing S] [Algebra K S] : G.Point S →* Matrix ι ι S where
  toFun g := V.matrixOf b g.eval.toLinearMap
  map_one' := V.matrixOf_one b
  map_mul' g h := by rw [Point.mul_lin,V.matrixOf_conv]

theorem pointMatrix_apply (g : G.Point S) (i j : ι) :
    V.pointMatrix b S g i j = g.eval (V.entry b i j) := rfl

theorem pointMatrix_extend (f : S →ₐ[K] T) (g : G.Point S) :
    V.pointMatrix b T (Point.extend f g) = (V.pointMatrix b S g).map f := rfl

theorem pointMatrix_inv (g : G.Point S) :
    V.pointMatrix b S g⁻¹ = (V.pointMatrix b S g)⁻¹ := by
  symm
  apply Matrix.inv_eq_left_inv
  rw [← map_mul,inv_mul_cancel,map_one]

/-- Equality with the matrix of the actual scalar-extended action. -/
theorem pointMatrix_onTest (g : G.Point S) :
    V.pointMatrix b S g =
      LinearMap.toMatrix (b.baseChange S) (b.baseChange S) (V.onTest S g) := by
  apply Matrix.ext
  intro i j
  rw [pointMatrix_apply,entry,V.coeff_onTest,LinearMap.toMatrix_apply,Module.Basis.baseChange_apply]
  generalize V.onTest S g (1 ⊗ₜ[K] b j) = t
  induction t using TensorProduct.inductionOn with
  | add t s ht hs => rw [map_add,ht,hs,map_add,Finsupp.add_apply]
  | tmul s m =>
    rw [LinearMap.liftBaseChange_tmul,LinearMap.comp_apply,
      Module.Basis.baseChange_repr_tmul,Module.Basis.coord_apply,smul_eq_mul,Algebra.smul_def]
    exact mul_comm _ _

def pointGL (S : Type) [CommRing S] [Algebra K S] : G.Point S →* Matrix.GeneralLinearGroup ι S :=
  (V.pointMatrix b S).toHomUnits

theorem pointGL_val (g : G.Point S) :
    (V.pointGL b S g).val = V.pointMatrix b S g := rfl

/-- This applies to closed immersions in GL even if the coordinate ring
requires inverse matrix entries among its generators. -/
def FaithfulOnTests : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra K S], Function.Injective (V.onTest S)

theorem MatrixEmbedding.onTests {V : G.Representation M} (h : V.MatrixEmbedding) :
    V.FaithfulOnTests := fun _ _ _ => h.faithful

theorem FaithfulOnTests.point_injective {V : G.Representation M} (h : V.FaithfulOnTests) :
    Function.Injective (V.pointMatrix b S) := by
  intro g k e
  rw [pointMatrix_onTest,pointMatrix_onTest] at e
  exact h S (LinearEquiv.injective _ e)

theorem FaithfulOnTests.gl_injective {V : G.Representation M} (h : V.FaithfulOnTests) :
    Function.Injective (V.pointGL b S) :=
  fun _ _ e => h.point_injective b (congrArg Units.val e)

end
end CharTwo.AffineGroup.Representation
