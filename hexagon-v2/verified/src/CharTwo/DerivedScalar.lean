import CharTwo.ManuscriptA
import CharTwo.BarScalarRational

/-!
# Change of field on actual self-Ext

The map is specified on chain endomorphisms lifted from arbitrary
normalized cycles. It commutes with restriction, even for nonsmooth
groups. For the reductive groups of Theorem A it intertwines the three
comparison maps.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open Bar.Resolution
set_option maxHeartbeats 900000

variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {G : AffineGroup K A} {J : AffineGroup K B}
    (L : Type) [Field L] [Algebra K L] [CharP L 2]
attribute [local instance] finite_first finite_dist

variable (G)
def scalarExt : G.FirstExt →+* (G.extendField L).FirstExt :=
  (G.extendField L).barExt.toAlgHom.toRingHom.comp
    ((G.scalarBarH L).comp G.barExt.symm.toAlgHom.toRingHom)

theorem scalarExt_bar (x : G.H) :
    G.scalarExt L (G.barExt x) = (G.extendField L).barExt (G.scalarBarH L x) := by
  change (G.extendField L).barExt (G.scalarBarH L (G.barExt.symm _)) = _
  rw [AlgEquiv.symm_apply_apply]

theorem scalarExt_extends : Scalar.Extends K L (G.scalarExt L) :=
  (G.scalarBarH_extends L).transport G.barExt (G.extendField L).barExt
    (fun x => (G.scalarExt_bar L x).symm)

def extendExt : L ⊗[K] G.FirstExt ≃ₐ[L] (G.extendField L).FirstExt :=
  (G.scalarExt_extends L).equiv

theorem extendExt_tmul (c : L) (x : G.FirstExt) :
    G.extendExt L (c ⊗ₜ[K] x) = c • G.scalarExt L x :=
  (G.scalarExt_extends L).equiv_tmul c x

theorem extendExt_cycle (c : L) (z : Bar.cycles K G.Aug) :
    G.extendExt L (c ⊗ₜ[K] homotopyClass G.aug (liftCycles G.aug z)) =
      c • homotopyClass (G.extendField L).aug
        (liftCycles (G.extendField L).aug (G.scalarBarCycles L z)) := by
  exact (G.extendExt_tmul L c (G.barExt (Bar.cls K G.Aug z))).trans
    (congrArg (c • ·) ((G.scalarExt_bar L _).trans
      (congrArg (G.extendField L).barExt (G.scalarBarH_cls L z))))

theorem extendExt_bar :
    (G.extendField L).barExt.toAlgHom.comp (G.extendBarH L).toAlgHom =
      (G.extendExt L).toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id L L) G.barExt.toAlgHom) :=
  (G.scalarBarH_extends L).square (G.scalarExt_extends L) _ _ (fun x => (G.scalarExt_bar L x).symm)

def extComponent (q : ℕ) : Module.End K G.FirstExt :=
  G.barExt.toLinearMap.comp ((Bar.component K G.Aug q).comp G.barExt.symm.toLinearMap)

theorem extComponent_bar (q : ℕ) (x : G.H) :
    G.extComponent q (G.barExt x) = G.barExt (Bar.component K G.Aug q x) := by
  change G.barExt (Bar.component K G.Aug q (G.barExt.symm _)) = _
  rw [AlgEquiv.symm_apply_apply]

theorem scalarExt_component (q : ℕ) (x : G.FirstExt) :
    (G.extendField L).extComponent q (G.scalarExt L x) = G.scalarExt L (G.extComponent q x) := by
  obtain ⟨a,rfl⟩ := G.barExt.surjective x
  rw [G.scalarExt_bar,extComponent_bar,extComponent_bar,G.scalarExt_bar,G.scalarBarH_component]

theorem extendExt_degree (q : ℕ) :
    ((G.FirstExtq q).baseChange L).map (G.extendExt L).toLinearMap =
      (G.extendField L).FirstExtq q := by
  apply (G.scalarExt_extends L).grade_projection _ _ _ _ (G.scalarExt_component L q)
  · intro x
    obtain ⟨b,rfl⟩ := G.barExt.surjective x
    rw [G.extComponent_bar,barExt_mem_iff]
    exact Bar.component_mem K G.Aug b q
  · intro y hy
    obtain ⟨b,rfl⟩ := (G.extendField L).barExt.surjective y
    rw [barExt_mem_iff] at hy
    rw [extComponent_bar,Bar.component_same hy]
  · intro x hx
    obtain ⟨b,rfl⟩ := G.barExt.surjective x
    rw [G.scalarExt_bar,barExt_mem_iff]
    exact G.scalarBarH_degree L ((G.barExt_mem_iff q b).mp hx)

variable {G}
theorem Hom.scalarExt_natural (f : G.Hom J) (x : J.FirstExt) :
    (f.scalarExtension L).pullExt (J.scalarExt L x) = G.scalarExt L (f.pullExt x) := by
  obtain ⟨b,rfl⟩ := J.barExt.surjective x
  rw [J.scalarExt_bar,Hom.pullExt_barExt,Hom.pullExt_barExt,G.scalarExt_bar,f.scalarBarH_natural]

theorem Hom.extendExt_natural (f : G.Hom J) :
    (f.scalarExtension L).pullExt.comp (J.extendExt L).toAlgHom =
      (G.extendExt L).toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id L L) f.pullExt) :=
  (J.scalarExt_extends L).square (G.scalarExt_extends L) _ _ (f.scalarExt_natural L)

end
end CharTwo.AffineGroup
