import CharTwo.LocalBasisChange

/-!
# The linear part of the restricted square is ad x

Translating a square-zero point adds its commutator vector field to
the original differential. In the adapted basis this field has exactly
the paired form.
-/

namespace CharTwo.Restricted
noncomputable section
open Local Local.Pairs MvPolynomial
set_option autoImplicit false
variable {K W V ι κ I J : Type} [Field K] [AddCommGroup W] [Module K W]
    [NonUnitalRing V] [Module K V] [IsScalarTower K V V] [SMulCommClass K V V] [CharP K 2]
    (P : Restricted K W V ι)

omit [IsScalarTower K V V] [SMulCommClass K V V] [CharP K 2] in
theorem atVector_translate (x y : W) (p : Q ι K) :
    P.atVector y (translate (P.basis.repr x) p) = P.atVector (x+y) p := by
  have h : (P.atVector y).comp (translate (P.basis.repr x)) = P.atVector (x+y) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, translate_X, map_add, atVector_X, atVector_C, atVector_X,
      map_add, Finsupp.add_apply, add_comm]
  exact DFunLike.congr_fun h p

theorem atVector_d_X [Fintype ι] (y : W) (i : ι) :
    P.atVector y (P.D.d (X i)) = P.basis.repr (P.squareMap y) i := by
  rw [← P.linear_coord i, atVector_d_linear, Module.Basis.coord_apply]

theorem atVector_linearize [Fintype ι] (x : W) (hx : P.squareMap x = 0) (y : W) (i : ι) :
    P.atVector y (linearize (P.basis.repr x) P.D (X i)) = P.basis.repr (P.ad x y) i := by
  rw [linearize_X, map_sub, P.atVector_translate, atVector_d_X, atVector_d_X, squareMap_add,
    hx, zero_add, map_add, Finsupp.add_apply, add_sub_cancel_left]

omit [CharP K 2] in
theorem rebase_ad (b : Module.Basis κ K W) (x y : W) :
    (P.rebase b).ad x y = P.ad x y := by
  apply P.inj
  exact ((P.rebase b).incl_ad x y).trans (P.incl_ad x y).symm

variable (x : W) (hx : P.squareMap x = 0) [Fintype I] [Fintype J]
    (B : Operator.Bases (P.central x hx) I J)

def splitAt : Split (Slots I J) K :=
  centered (P.rebase B.basis).quadratic
    ((P.rebase B.basis).zeroOf x ((P.rebase_sq B.basis x).trans hx))

def chartAt [Fintype ι] : Chart (P.zeroOf x hx) (P.splitAt x hx B) :=
  P.chartTo (P.rebase B.basis) (P.rebase_sq B.basis) x hx

theorem split_linear (w : W) (s : Slots I J) :
    (P.rebase B.basis).atVector w ((P.splitAt x hx B).d₀ (X s)) =
      B.basis.repr (P.ad x w) s := by
  have h := (P.rebase B.basis).atVector_linearize x ((P.rebase_sq B.basis x).trans hx) w s
  rw [P.rebase_ad] at h
  exact h

theorem split_quadratic (w : W) (s : Slots I J) :
    (P.rebase B.basis).atVector w ((P.splitAt x hx B).d₁ (X s)) =
      B.basis.repr (P.squareMap w) s := by
  have h := (P.rebase B.basis).atVector_d_X w s
  rw [P.rebase_sq] at h
  exact h

theorem paired : Paired (P.splitAt x hx B) := by
  let S := P.rebase B.basis
  let F := P.splitAt x hx B
  constructor
  · intro i
    apply S.vector_ext (by decide : 1 ≤ 2) (F.linear _) (isHomogeneous_X _ _)
    intro w
    exact (P.split_linear x hx B w _).trans ((B.u_δ w i).trans (S.atVector_X w _).symm)
  · intro j
    apply S.vector_ext (by decide : 1 ≤ 2) (F.linear _) (isHomogeneous_zero _ _ _)
    intro w
    exact (P.split_linear x hx B w _).trans ((B.z_δ w j).trans (map_zero _).symm)
  · intro i
    apply S.vector_ext (by decide : 1 ≤ 2) (F.linear _) (isHomogeneous_zero _ _ _)
    intro w
    exact (P.split_linear x hx B w _).trans ((B.v_δ w i).trans (map_zero _).symm)

end
end CharTwo.Restricted
