import TargetBridgeProduct

/-! The two projections read the two tensor factors in the same local
ring of the product. Recover every prime on the affine product this way. -/
namespace TargetBridge
open TopologicalSpace PrimeSpectrum LRS Algebra.TensorProduct CharTwo.AffineGroup
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K Y Z D : Type} [Field K] [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace D] {P : LRS K Y} {Q : LRS K Z} {M : LRS K D}
    {R B C : Type} [CommRing R] [Algebra K R] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {U : Opens Y} {V : Opens Z}

def Chart.pullAt (c : Chart P R U) (f : Hom M P) {x : D} (m : f.pt x ∈ U) :
    R →ₐ[K] M.stalk x := (f.map x).comp (c.eval ⟨_,m⟩)

theorem Chart.pull_test (c : Chart P R U) (f : Hom M P) (u : Hom (Spec K C) M)
    (l : R →ₐ[K] C) (h : f.comp u = c.fromSpec l) (p : PrimeSpectrum C)
    (m : f.pt (u.pt p) ∈ U) :
    (u.map p).comp (c.pullAt f m) = (Chart.atCoord K p).comp l := by
  apply AlgHom.ext
  intro r
  exact (Hom.of_eq h p m (c.from_mem l p) (c.coord r)).trans (c.from_coord l p r)

namespace Binary
variable (b : Binary P Q M) (c : Chart P R U) (d : Chart Q B V)

theorem pull_tensor (q : PrimeSpectrum (R ⊗[K] B))
    (m : b.fst.pt ((b.rectangle c d).pt q) ∈ U)
    (n : b.snd.pt ((b.rectangle c d).pt q) ∈ V) :
    ((b.rectangle c d).map q).comp
      (productMap (c.pullAt b.fst m) (d.pullAt b.snd n)) = Chart.atCoord K q := by
  have hl := c.pull_test b.fst (b.rectangle c d) (includeLeft : R →ₐ[K] R ⊗[K] B)
    (b.left _ _) q m
  have hr := d.pull_test b.snd (b.rectangle c d) (includeRight : B →ₐ[K] R ⊗[K] B)
    (b.right _ _) q n
  rw [comp_productMap]
  apply Algebra.TensorProduct.ext
  · exact (productMap_left _ _).trans hl
  · exact (productMap_right _ _).trans hr

theorem tensor_kernel (q : PrimeSpectrum (R ⊗[K] B)) :
    ∃ (m : b.fst.pt ((b.rectangle c d).pt q) ∈ U)
      (n : b.snd.pt ((b.rectangle c d).pt q) ∈ V),
      ∀ a : R ⊗[K] B, a ∈ q.asIdeal ↔
        ¬ IsUnit (productMap (c.pullAt b.fst m) (d.pullAt b.snd n) a) := by
  let l := c.fromSpec (includeLeft : R →ₐ[K] R ⊗[K] B)
  let r := d.fromSpec (includeRight : B →ₐ[K] R ⊗[K] B)
  have hl : b.fst.pt ((b.rectangle c d).pt q) = l.pt q :=
    congrArg (fun f => Hom.pt f q) (b.left l r)
  have hr : b.snd.pt ((b.rectangle c d).pt q) = r.pt q :=
    congrArg (fun f => Hom.pt f q) (b.right l r)
  have m : b.fst.pt ((b.rectangle c d).pt q) ∈ U := hl.symm ▸ c.from_mem _ q
  have n : b.snd.pt ((b.rectangle c d).pt q) ∈ V := hr.symm ▸ d.from_mem _ q
  refine ⟨m,n,fun a => ?_⟩
  have he := DFunLike.congr_fun (b.pull_tensor c d q m n) a
  have e : IsUnit (Chart.atCoord K q a) ↔ a ∉ q.asIdeal :=
    IsLocalization.AtPrime.isUnit_to_map_iff _ q.asIdeal a
  exact not_not.symm.trans (not_congr (e.symm.trans
    ((iff_of_eq (congrArg IsUnit he.symm)).trans ((b.rectangle c d).unit q _))))

#print axioms pull_tensor
#print axioms tensor_kernel

end Binary
end
end TargetBridge
