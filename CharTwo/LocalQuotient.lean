import CharTwo.LocalTangent
import CharTwo.LocalResidualDifferential

/-!
# The residual cochains are those of the centralizer quotient

Evaluation on kernel vectors identifies the residual quadratic
field with the restricted square induced on ker(ad x)/im(ad x).
The coefficient identities hold already in the symmetric algebra.
-/

namespace CharTwo.Restricted
noncomputable section
open Local Local.Pairs MvPolynomial
set_option autoImplicit false

variable {K W V ι I J : Type} [Field K] [AddCommGroup W] [Module K W]
    [NonUnitalRing V] [Module K V] [IsScalarTower K V V] [SMulCommClass K V V] [CharP K 2]
    (P : Restricted K W V ι) (x : W) (hx : P.squareMap x = 0)
    [Fintype I] [Fintype J] (B : Operator.Bases (P.central x hx) I J)
    (hs : P.Stable x)

local notation "T" => P.central x hx

include hs in
theorem quadratic_kernel (w : (T).kernel) (j : J) :
    aeval (B.basis.repr w.val) ((P.splitAt x hx B).d₁ (X (z j))) =
      B.res.repr (P.residueSq x hx ((T).inside.mkQ w)) j := by
  rw [P.residueSq_mk x hx hs, ← B.z_kernel]
  exact P.split_quadratic x hx B w.val _

include hs in
theorem residual_eval (c : (T).Residue) (j : J) :
    aeval (B.res.repr c) (Pairs.residual (P.splitAt x hx B) j) =
      B.res.repr (P.residueSq x hx c) j := by
  rw [Pairs.residual, onSection_eval]
  obtain ⟨w, hw⟩ := B.basis.equivFun.surjective (pad (I := I) (B.res.repr c))
  rw [Module.Basis.equivFun_apply] at hw
  have hm : w ∈ (T).kernel := (B.kernel_iff w).mpr fun i => congrFun hw (Pairs.v i)
  let b : (T).kernel := ⟨w,hm⟩
  have he : (T).inside.mkQ b = c := by
    apply B.res.ext_elem
    intro l
    rw [← B.z_kernel]
    exact congrFun hw (z l)
  rw [← hw]
  exact (P.quadratic_kernel x hx B hs b j).trans (by rw [he])

include hs in
theorem quotient_descends : Descends (P.splitAt x hx B) := by
  intro j
  apply residual_descends
  intro y hy
  obtain ⟨w, hw⟩ := B.basis.equivFun.surjective y
  rw [Module.Basis.equivFun_apply] at hw
  subst y
  let b : (T).kernel := ⟨w, (B.kernel_iff w).mpr hy⟩
  have he : (fun l => B.basis.repr w (z l)) = ⇑(B.res.repr ((T).inside.mkQ b)) :=
    funext (B.z_kernel b)
  rw [he, P.residual_eval x hx B hs]
  exact P.quadratic_kernel x hx B hs b j

/-- The polynomial differential of the centralizer quotient. -/
def quotientD : Differential K (Q J K) :=
  residualD (P.paired x hx B) (P.quotient_descends x hx B hs)

theorem quotient_quadratic : Vertex.Quadratic (P.quotientD x hx B hs) :=
  residualD_quadratic _ _

theorem quotient_X (c : (T).Residue) (j : J) :
    aeval (B.res.repr c) ((P.quotientD x hx B hs).d (X j)) =
      B.res.repr (P.residueSq x hx c) j := by
  rw [quotientD, residualD_X]
  exact P.residual_eval x hx B hs c j

/-- The cochain formula on every linear form of the quotient. -/
theorem quotient_linear (c : (T).Residue) (f : (T).Residue →ₗ[K] K) :
    aeval (B.res.repr c) ((P.quotientD x hx B hs).d (∑ j, X j * C (f (B.res j)))) =
      f (P.residueSq x hx c) := by
  have he : ∀ j, (P.quotientD x hx B hs).d (C (f (B.res j))) = 0 :=
    fun _ => Derivation.map_algebraMap _ _
  rw [map_sum, map_sum]
  simp only [Differential.product, he, mul_zero, zero_add, map_mul, aeval_C,
    Algebra.algebraMap_self_apply, P.quotient_X]
  simpa only [map_sum, map_smul, smul_eq_mul, mul_comm] using
    congrArg f (B.res.sum_repr (P.residueSq x hx c))

theorem quotient_model : Model (P.splitAt x hx B) (P.quotientD x hx B hs) :=
  residualModel _ _

end
end CharTwo.Restricted
