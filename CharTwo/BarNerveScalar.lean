import CharTwo.BarNervePull
import CharTwo.BarScalarDGA

/-!
# Scalar extension of the full regular complex
The construction uses the change of field on the first kernel and
its distribution algebra. No smoothness assumption is needed.
-/
namespace CharTwo.AffineGroup
noncomputable section
open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight productMap productMap_apply_tmul)
open Bar.Nerve
variable {K A R S T : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
  (G : AffineGroup K A)

variable [Algebra.FiniteType K A]
attribute [local instance] finite_first
variable (L : Type) [Field L] [Algebra K L] [CharP L 2]
attribute [local instance] finite_dist finiteAug

/-- Scalar extension of full distributions as substitutions of bar arguments. -/
def nerveChange : Bar.Change K L G.Dist (G.extendField L).Dist where
  into := G.scalarDist L
  mul := map_mul _
  span x := by
    obtain ⟨t,rfl⟩ := (G.extendDist L).surjective x
    induction t using TensorProduct.inductionOn with
    | add s t hs ht => rw [map_add]; exact Submodule.add_mem _ hs ht
    | tmul c a =>
      rw [G.extendDist_tmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self a))
  lift u := by
    obtain ⟨a,ha⟩ := (Module.evalEquiv K G.First).surjective
      (u.comp (Dual.equiv G.firstGroup).symm.toLinearMap)
    refine ⟨testLetter (G.extendField L).firstGroup (G.scalarFirst L a),fun x => ?_⟩
    change (G.scalarDist L x).lin (G.scalarFirst L a) = _
    rw [G.scalarDist_apply]
    exact congrArg (algebraMap K L) (LinearMap.congr_fun ha x.lin)

theorem nerveChange_semilinear : (G.nerveChange L).Semilinear :=
  ⟨map_add (G.scalarDist L),G.scalarDist_smul L⟩

theorem nerveChange_edge :
    (G.nerveChange L).cochain (edge G.aug) = edge (G.extendField L).aug :=
  (G.nerveChange L).cochain_letter (G.scalarDist_aug L)

theorem nerveChange_delta (z : Bar.Cochain K G.Dist) :
    (G.nerveChange L).cochain (delta G.aug z) =
      delta (G.extendField L).aug ((G.nerveChange L).cochain z) := by
  rw [delta_apply, delta_apply, map_add, map_add, map_mul, map_mul, nerveChange_edge,
    Bar.Change.cochain_d]

theorem nerveChange_res (z : Bar.Cochain K G.Dist) :
    res (G.extendField L).aug ((G.nerveChange L).cochain z) =
      G.scalarBar L (res G.aug z) := by
  apply G.scalarBar_unique L
  intro l
  rw [res_apply, res_apply]
  have e : (l.map (G.scalarAug L)).map Subtype.val =
      (l.map Subtype.val).map (G.nerveChange L).into := by rw [List.map_map, List.map_map]; rfl
  rw [e, Bar.Change.cochain_apply]

theorem nerveChange_inc (z : Bar.Cochain K G.Aug) :
    (G.nerveChange L).cochain (inc G.aug z) = inc (G.extendField L).aug (G.scalarBar L z) := by
  apply (G.nerveChange L).unique
  intro l
  rw [Bar.Change.cochain_apply, inc_apply, inc_apply]
  have e : (l.map (G.nerveChange L).into).map (Bar.Resolution.reduced (G.extendField L).aug) =
      (l.map (Bar.Resolution.reduced G.aug)).map (G.scalarAug L) := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun x _ => (G.scalarAug_reduced L x).symm
  rw [e, scalarBar_apply]

def scalarNerve : G.FirstCochains →+* (G.extendField L).FirstCochains :=
  (functions (G.extendField L).firstGroup).toRingEquiv.toRingHom.comp
    ((G.nerveChange L).cochain.comp (functions G.firstGroup).symm.toRingEquiv.toRingHom)

theorem scalarNerve_apply (f : G.FirstCochains) :
    G.scalarNerve L f = functions (G.extendField L).firstGroup
      ((G.nerveChange L).cochain ((functions G.firstGroup).symm f)) := rfl

@[simp] theorem scalarNerve_functions (z : Bar.Cochain K G.Dist) :
    G.scalarNerve L (functions G.firstGroup z) =
      functions (G.extendField L).firstGroup ((G.nerveChange L).cochain z) := by
  rw [scalarNerve_apply, AlgEquiv.symm_apply_apply]

theorem scalarNerve_d (f : G.FirstCochains) :
    G.scalarNerve L (G.firstD f) = (G.extendField L).firstD (G.scalarNerve L f) := by
  obtain ⟨z,rfl⟩ := (functions G.firstGroup).surjective f
  rw [firstD, firstD, Bar.Nerve.Regular.d, Bar.Nerve.Regular.d, differential_e,
    scalarNerve_functions, scalarNerve_functions, differential_e]
  exact congrArg (functions _) (G.nerveChange_delta L z)

theorem scalarNerve_distributions (f : G.FirstCochains) :
    distributions (G.extendField L).firstGroup (G.scalarNerve L f) =
      G.scalarBar L (distributions G.firstGroup f) := by
  rw [distributions_eq, scalarNerve_apply, AlgEquiv.symm_apply_apply, distributions_eq]
  exact G.nerveChange_res L _

theorem scalarNerve_realize (f : Bar.Cochain K G.Aug) :
    G.scalarNerve L (realizeBar G.firstGroup f) =
      realizeBar (G.extendField L).firstGroup (G.scalarBar L f) := by
  rw [realizeBar_eq, scalarNerve_functions, realizeBar_eq]
  exact congrArg (functions _) (G.nerveChange_inc L _)

theorem scalarNerve_degree {n : ℕ} {f : G.FirstCochains} (hf : f.Homogeneous n) :
    (G.scalarNerve L f).Homogeneous n := by
  obtain ⟨z,rfl⟩ := (functions G.firstGroup).surjective f
  rw [scalarNerve_functions, functions_homogeneous]
  have e := (G.nerveChange L).cochain_part n z
  rw [Bar.part_same ((functions_homogeneous z n).mp hf)] at e
  exact e ▸ Bar.part_mem _ _

theorem scalarNerve_normalized {f : G.FirstCochains} (hf : f.Normalized) :
    (G.scalarNerve L f).Normalized := by
  rw [← realize_distributions_iff, scalarNerve_distributions, ← scalarNerve_realize,
    (realize_distributions_iff f).mpr hf]

/-- Extension of scalars on the entire graded cochain algebra. -/
def extendNerve : L ⊗[K] G.FirstCochains ≃ₐ[L] (G.extendField L).FirstCochains :=
  ((Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L)
    (functions G.firstGroup).symm).trans (G.nerveChange_semilinear L).dgaEquiv).trans
      (functions (G.extendField L).firstGroup)

theorem extendNerve_tmul (c : L) (f : G.FirstCochains) :
    G.extendNerve L (c ⊗ₜ[K] f) = c • G.scalarNerve L f := by
  change functions _ ((G.nerveChange_semilinear L).dgaEquiv
    (c ⊗ₜ[K] (functions G.firstGroup).symm f)) = _
  rw [Bar.Change.Semilinear.dgaEquiv_tmul, map_smul, scalarNerve_apply]

theorem extendNerve_d (x : L ⊗[K] G.FirstCochains) :
    G.extendNerve L (G.firstD.baseChange L x) =
      (G.extendField L).firstD (G.extendNerve L x) := by
  induction x using TensorProduct.inductionOn with
  | tmul c z => rw [LinearMap.baseChange_tmul, extendNerve_tmul, extendNerve_tmul, map_smul,
      scalarNerve_d]
  | add s t hs ht => simp only [map_add,hs,ht]


end
end CharTwo.AffineGroup
