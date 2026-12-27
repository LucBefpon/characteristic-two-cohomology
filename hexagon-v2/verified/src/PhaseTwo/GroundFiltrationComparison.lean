import PhaseTwo.GroundFiltrationAlgebra
import PhaseTwo.GroundFiltrationPair
import PhaseTwo.HeightKernelLayerScalar

/-! # Semilinear comparison on literal scalar-extended subquotients -/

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


open HeightField HeightKernel
variable [Algebra.FiniteType K A] {X : G.frobeniusTwist.AlgebraAction R}
    {Y : (G.extendField L).AlgebraAction S} (p : Geometric X Y i)
    {P Q : Submodule K R} {U W : Submodule L S}

theorem compare_piece (hp : extendSpace p.scalar P = U) (hq : extendSpace p.scalar Q = W)
    (hle : P ≤ Q) :
    Nonempty (OnPiece (algebraForm p) P Q (Untwist.sub U) (Untwist.sub W)) := by
  obtain ⟨f,hf⟩ := piece_scalar p.scalar hp hq hle
  obtain ⟨b,hb,hs⟩ := piece_untwist U W
  let e := restrictSpace p.scalar Q W hq
  have he (x : L ⊗[K] Q) : (e x).val = p.scalar.equiv (Q.subtype.baseChange L x) := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,Submodule.coe_add,hx,hy,map_add,map_add]
    | tmul c x =>
      rw [LinearMap.baseChange_tmul,p.scalar.equiv_tmul]
      exact restrictSpace_tmul _ _ _ _ _ _
  have hf' (x : L ⊗[K] Q) :
      f ((HeightKernel.project P Q).baseChange L x) = HeightKernel.project U W (e x) := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
    | tmul c x => rw [LinearMap.baseChange_tmul]; exact hf c x
  let j (x : Untwist.sub W) : W := ⟨x.val.val,x.property⟩
  refine ⟨⟨fun x => e.symm (j x),?_,b.trans f.symm.toAddEquiv,?_,?_⟩⟩
  · intro x
    apply p.scalar.equiv.injective
    change p.scalar.equiv (Q.subtype.baseChange L (e.symm (j x))) =
      p.scalar.equiv (p.scalar.equiv.symm x.val.val)
    rw [← he,e.apply_symm_apply,p.scalar.equiv.apply_symm_apply]
  · intro c x
    change f.symm (b (c • x)) = c^2 • f.symm (b x)
    rw [hs,map_smul]
  intro x
  apply f.injective
  change f (f.symm (b (HeightKernel.project _ _ x))) =
    f ((HeightKernel.project P Q).baseChange L (e.symm (j x)))
  rw [f.apply_symm_apply,hb,hf',e.apply_symm_apply]

end
end PhaseTwo.GroundFiltration
