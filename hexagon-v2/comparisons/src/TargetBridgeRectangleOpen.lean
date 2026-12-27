import TargetBridgeRectangle
import TargetBridgeTensor

/-! Recover the topology of the affine product chart from actual tensor
coordinates on the open of the product. No local chart on M is used. -/
namespace TargetBridge.Binary
open TopologicalSpace PrimeSpectrum LRS Algebra.TensorProduct
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 770000

variable {K R B Y Z D : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing B] [Algebra K B] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace D]
    {P : LRS K Y} {Q : LRS K Z} {M : LRS K D} {U : Opens Y} {V : Opens Z}
    (b : Binary P Q M) (c : Chart P R U) (d : Chart Q B V)

def coords : R ⊗[K] B →ₐ[K] M.obj (b.dom (U := U) (V := V)) :=
  productMap ((M.res inf_le_left).comp ((b.fst.pull U).comp c.coord))
    ((M.res inf_le_right).comp ((b.snd.pull V).comp d.coord))

theorem coords_germ {y : D} (m : y ∈ b.dom (U := U) (V := V)) :
    (M.germ m).comp (b.coords c d) = productMap (c.pullAt b.fst m.1) (d.pullAt b.snd m.2) := by
  erw [coords,comp_productMap]
  apply congrArg₂ productMap
  · apply AlgHom.ext
    intro r
    exact (M.germ_res inf_le_left m (b.fst.pull U (c.coord r))).trans
      (b.fst.pull_germ _ m.1 _)
  · apply AlgHom.ext
    intro r
    exact (M.germ_res inf_le_right m (b.snd.pull V (d.coord r))).trans
      (b.snd.pull_germ _ m.2 _)

theorem coords_pull (q : PrimeSpectrum (R ⊗[K] B)) (t : R ⊗[K] B) :
    (b.rectangle c d).map q (M.germ (b.landing c d q) (b.coords c d t)) = Chart.atCoord K q t :=
  (congrArg ((b.rectangle c d).map q)
    (DFunLike.congr_fun (b.coords_germ c d (b.landing c d q)) t)).trans
      (DFunLike.congr_fun (b.pull_tensor c d q (b.landing c d q).1 (b.landing c d q).2) t)

theorem coords_unit (q : PrimeSpectrum (R ⊗[K] B)) (t : R ⊗[K] B) :
    IsUnit (M.germ (b.landing c d q) (b.coords c d t)) ↔ q ∈ basicOpen t := by
  rw [←(b.rectangle c d).unit q,b.coords_pull]
  exact IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime q.asIdeal) q.asIdeal t

theorem rectangle_injective : Function.Injective (b.rectangle c d).pt := by
  intro x y h
  apply PrimeSpectrum.ext
  ext t
  apply not_iff_not.mp
  let m : ∀ z ∈ b.dom (U := U) (V := V), Prop :=
    fun _ hz => IsUnit (M.germ hz (b.coords c d t))
  have eq (x y : D) (mx : x ∈ b.dom (U := U) (V := V))
      (my : y ∈ b.dom (U := U) (V := V)) (e : x = y) : m x mx ↔ m y my := by subst y; rfl
  exact (b.coords_unit c d x t).symm.trans
    ((eq _ _ (b.landing c d x) (b.landing c d y) h).trans (b.coords_unit c d y t))

theorem rectangle_emb : Topology.IsOpenEmbedding (b.rectangle c d).pt := by
  apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (b.rectangle c d).cont (b.rectangle_injective c d)
  intro W hw
  apply isOpen_iff_forall_mem_open.mpr
  rintro _ ⟨q,hq,rfl⟩
  obtain ⟨_,⟨t,rfl⟩,m,k⟩ := isTopologicalBasis_basic_opens.exists_subset_of_mem_open hq hw
  obtain ⟨N,n,j,h⟩ := M.unit_near (b.landing c d q) (b.coords c d t)
    ((b.coords_unit c d q t).mpr m)
  refine ⟨N,?_,N.isOpen,n⟩
  intro y hy
  obtain ⟨p,rfl⟩ := (b.rectangle_range c d).symm.subset (j hy)
  have hu := h.map (M.germ hy)
  rw [M.germ_res] at hu
  exact ⟨p,k ((b.coords_unit c d p t).mp hu),rfl⟩

#print axioms coords_germ
#print axioms coords_pull
#print axioms rectangle_emb

end
end TargetBridge.Binary
