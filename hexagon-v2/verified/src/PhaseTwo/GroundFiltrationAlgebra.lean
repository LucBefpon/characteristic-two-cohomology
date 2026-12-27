import PhaseTwo.GroundFiltrationForm

/-! # Semilinear comparison for an algebra action on the relative twist -/

namespace PhaseTwo.GroundFiltration
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
variable {K A M L N : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {G : AffineGroup K A} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] [AddCommGroup N] [Module L N]
    {V : G.frobeniusTwist.Representation M} {Z : (G.extendField L).Representation N}
    {F : (G.extendField L).Flag} {d : F.Data}
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
open UpperField
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra L S]
    {i : R →+* S}


omit [CharP K 2] [CharP L 2] [IsAlgClosed L] in
theorem onTest_scalar {X : G.AlgebraAction R} {Y : (G.extendField L).AlgebraAction S}
    (h : Scalar.Extends K L i) (he : ∀ x, Y.ρ (i x) = h.coactionMap A (X.ρ x))
    (g : (G.extendField L).Point L) (z : L ⊗[K] R) :
    h.equiv (X.rep.onTest L (G.restrictPoint L L g) z) = Y.act g (h.equiv z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul c x =>
    rw [Representation.onTest_tmul,map_smul,h.equiv_tmul,map_smul]
    apply congrArg (c • ·)
    change h.equiv (Representation.specialize (G.restrictPoint L L g).eval.toLinearMap (X.ρ x)) =
      specialize S g (Y.ρ (i x))
    rw [he]
    generalize X.ρ x = t
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
    | tmul x a =>
      rw [Representation.specialize_tmul,h.equiv_tmul,h.coactionMap_tmul,specialize_simple]
      rfl

variable [Algebra.FiniteType K A] {X : G.frobeniusTwist.AlgebraAction R}
    {Y : (G.extendField L).AlgebraAction S} (p : Geometric X Y i)

def algebraForm : Form X.rep p.ordinary.rep where
  e := (Untwist.of L S).symm.toAddEquiv.trans p.scalar.equiv.symm.toAddEquiv
  smul c x := by
    change p.scalar.equiv.symm (c • x).val = c^2 • p.scalar.equiv.symm x.val
    rw [Untwist.val_smul,map_smul]
  act g x := by
    apply p.scalar.equiv.injective
    change p.scalar.equiv (p.scalar.equiv.symm (p.ordinary.rep.onPoints g x).val) =
      p.scalar.equiv (X.rep.onTest L _ (p.scalar.equiv.symm x.val))
    rw [p.scalar.equiv.apply_symm_apply,onTest_scalar p.scalar p.coaction,
      p.scalar.equiv.apply_symm_apply,p.points,AlgebraAction.act_rep]
    exact congrArg Untwist.val (Y.untwist_act p.smooth p.factors g x)

end
end PhaseTwo.GroundFiltration
