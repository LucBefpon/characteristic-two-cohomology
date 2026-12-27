import CharTwo.VertexDualityCompare
import CharTwo.VertexStageFixed
import CharTwo.SymbolAdjunctionTensor

/-!
# Rationality of the ambient Ext comparison

Multiplication is a morphism of rational representations for the
diagonal tensor action.  The full ordinary group is used, including
arbitrary sums of internal degrees.
-/
namespace CharTwo.Canonical.Ambient
noncomputable section
set_option autoImplicit false
variable {K P R : Type} [Field K] [CommRing P] [Algebra K P]
    [CommRing R] [Algebra K R] [Algebra P R] [IsScalarTower K P R]
    {U : IndexedAlgebra K P ℤ} {W : IndexedAlgebra K R ℤ}
    (L : Internal U) (N : Internal W) (H : Over U W)
    {n D s : ℕ} {w : Omega W D D} (hw : Generates w)
    (Z : Generator U W n ((D : ℤ) - s))
    {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {X : G.AlgebraAction P} {Y : G.AlgebraAction R}
    (hd : G.separating) (h : Compatible X Y)
    (hX : Graded U X) (hY : Graded W Y)
    (h0 : ∀ x ∈ W.space 0, ∃ c : K, x = c • (1 : R))
    (hc : CharacterFree G) (hx : CentralTrivial X) (hy : CentralTrivial Y)
open AffineGroup
open scoped TensorProduct

namespace Generator

variable {p : ℤ} (E : Generator U W n p)

include L N H hX hY h0 hc hx hy hd E in
theorem rational :
    ∃! V : G.Representation (Ext K P R n), ∀ g z, V.onPoints g z = extAction h n g z := by
  apply Stage.rational hd (extAction h n)
  intro z
  obtain ⟨a,rfl⟩ := E.linear.surjective z
  exact ((Stage.Regular.ring Y a).map E.linear.toLinearMap).congr
    fun g => (E.equivariant h g L N H hX hY h0 hc hx hy a).symm

def tensorMul : R ⊗[K] Ext K P R n →ₗ[K] Ext K P R n :=
  letI := E.extModule
  letI := E.tower
  TensorProduct.lift (Algebra.lsmul K (A := R) K (Ext K P R n)).toLinearMap

theorem tensorMul_apply (a : R) (z : Ext K P R n) :
    E.tensorMul (a ⊗ₜ[K] z) = mult a z := E.actual a z

theorem tensorMul_test (V : G.Representation (Ext K P R n))
    (hv : ∀ g z, V.onPoints g z = extAction h n g z) :
    (Y.rep.tensor V hd).TestMap V E.tensorMul := by
  apply Stage.test hd
  intro g t
  induction t using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add,hu,hv]
  | tmul a z =>
    rw [Representation.tensor_points,hv,hv,Y.act_rep,tensorMul_apply,tensorMul_apply,
      extAction_mult]

end Generator

variable (V : G.Representation (Ext K P R n)) (hv : ∀ g z, V.onPoints g z = extAction h n g z)
    (Q : G.Representation (sections W D))
    (hq : ∀ g z j, (Q.onPoints g z).val j = hY.omegaAction D j g (z.val j))
    (hg : ∀ g, hY.omegaAction D D g w = w)

include L H hX hY h0 hc hx hy hv hq hg in
theorem comparison_points (g : G.Point K) (y : sections W D) :
    V.onPoints g (comparison N hw Z y) = comparison N hw Z (Q.onPoints g y) := by
  obtain ⟨x,rfl⟩ := (hw.sectionsEquiv N).surjective y
  have he : Q.onPoints g (hw.sectionsEquiv N x) = hw.sectionsEquiv N (Y.act g x) :=
    Subtype.ext (funext fun j => (hq g _ j).trans (hw.section_action N hY hg g x j).symm)
  rw [he,comparison_apply,comparison_apply,hv]
  exact Z.equivariant h g L N H hX hY h0 hc hx hy x

include L H hX hY h0 hc hx hy hv hq hg hd in
theorem comparison_test :
    Q.TestMap V (comparison N hw Z).toLinearMap ∧
    V.TestMap Q (comparison N hw Z).symm.toLinearMap := by
  have he := comparison_points L N H hw Z h hX hY h0 hc hx hy V hv Q hq hg
  refine ⟨Stage.test hd _ _ _ he,Stage.test hd _ _ _ ?_⟩
  intro g z
  obtain ⟨y,rfl⟩ := (comparison N hw Z).surjective z
  change Q.onPoints g ((comparison N hw Z).symm _) = (comparison N hw Z).symm _
  rw [he,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]

end
end CharTwo.Canonical.Ambient
