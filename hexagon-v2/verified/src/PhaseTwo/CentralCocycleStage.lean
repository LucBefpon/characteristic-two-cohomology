import PhaseTwo.CentralCocycleZero
import PhaseTwo.CentralCocycleTensor

/-!
# The ordinary filtration as left modules
-/

noncomputable section
namespace PhaseTwo.CentralCocycle
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol Algebra.TensorProduct
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

abbrev stage (q : d.SectionData) (n : ℕ) := (q.cell.stages n).space

variable (q : d.SectionData)

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem stage_mono : Monotone (stage q) := by
  intro n m h
  exact q.cell.decomposition.level_mono
    (show heightCut n ≤ heightCut m by unfold heightCut; omega)

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem stage_scalar (c : K) : algebraMap K A c ∈ stage q 1 := by
  have hz : algebraMap K A c ∈ q.cell.weights.eig G.biaction (0,0) := by
    apply (G.commutesLR.eig_iff q.cell.unit).mpr
    constructor
    · rintro _ ⟨t,rfl⟩
      change Arc.leftPull _ _ = F.T.χ 0 (F.T.τ t) • _
      rw [AlgHom.commutes,Torus.χ_apply,character_zero,Units.val_one,one_smul]
    · rintro _ ⟨t,rfl⟩
      change G.rightPull _ _ = F.T.χ 0 (F.T.τ t) • _
      rw [AlgHom.commutes,Torus.χ_apply,character_zero,Units.val_one,one_smul]
  rintro ⟨g,h⟩ i hi
  have hn : i ≠ (0,0) := by
    rintro rfl
    change heightCut 1 < d.properHeight 0 + d.properHeight 0 at hi
    simp [heightCut,properHeight,centralSize] at hi
  have he : G.biaction (g,h) (algebraMap K A c) = algebraMap K A c :=
    by change Arc.leftPull _ (G.rightPull _ _) = _; rw [AlgHom.commutes,AlgHom.commutes]
  rw [he]
  exact q.cell.decomposition.proj_other hn hz

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem stage_move {n : ℕ} {a : A} (ha : a ∈ stage q n) (g : G.Point K) :
    G.regularL g a ∈ stage q n := by
  have h := q.cell.decomposition.level_stable (heightCut n) (g,1) a ha
  rw [biaction_apply,map_one,one_apply_eq_self] at h
  exact h

def rows (n : ℕ) : stage q (n+1) →ₗ[K] q.cell.FactorsAt q.labels n :=
  letI : ∀ i, Module.Finite K (G.Induced d.boundedWeights i) := q.finite
  q.cell.rows q.labels n

omit [CharP K 2] in
theorem rows_kernel (n : ℕ) (x : stage q (n+1)) :
    rows q n x = 0 ↔ x.val ∈ stage q n := by
  let : ∀ i, Module.Finite K (G.Induced d.boundedWeights i) := q.finite
  exact q.cell.rows_kernel q.covers n x

omit [CharP K 2] in
theorem rows_move (n : ℕ) (x : stage q (n+1)) (g : G.Point K) (i : q.labels.Index n) :
    rows q n ⟨_,stage_move q x.property g⟩ i =
      TensorProduct.map (inducedAct d.boundedWeights (q.labels.wt n i).1 g) LinearMap.id
        (rows q n x i) := by
  let : ∀ i, Module.Finite K (G.Induced d.boundedWeights i) := q.finite
  have h := q.cell.component_act _ (q.labels.height n i) (g,1) x
    ⟨_,stage_move q x.property g⟩ (by rw [biaction_apply,map_one,one_apply_eq_self])
  dsimp only at h
  rw [map_one] at h
  exact h.symm


omit [CharP K 2] in
theorem stage_one [IsDomain A] {a : A} (ha : a ∈ stage q 1) :
    a = algebraMap K A (G.ε a) := by
  have hfix (g : G.Point K) : G.regularL g a = a := by
    let x : stage q (0+1) := ⟨a,ha⟩
    let y : stage q (0+1) := ⟨_,stage_move q ha g⟩
    have he : rows q 0 (y-x) = 0 := by
      rw [map_sub]
      funext i
      rw [Pi.sub_apply,Pi.zero_apply]
      have hi := q.label_spec 0 i
      have hz := proper_zero hi.1 (hi.2.1.trans (by simp))
      have ht : inducedAct d.boundedWeights (q.labels.wt 0 i).1 g = LinearMap.id := by
        rw [hz]
        exact LinearMap.ext (fun v => trivial_sections q v g)
      have hm := rows_move q 0 x g i
      rw [ht,TensorProduct.map_id] at hm
      rw [show rows q 0 y i = rows q 0 x i from hm]
      exact sub_self _
    have h := (rows_kernel q 0 _).mp he
    rw [stage,q.cell.empty q.covers,Submodule.mem_bot] at h
    exact sub_eq_zero.mp h
  apply q.separates
  intro g
  have h := congrArg (fun b : A => G.regular b 1) (hfix g⁻¹)
  rw [regular_left,inv_inv,mul_one,regular_one] at h
  rw [AlgHom.commutes]
  exact h

end PhaseTwo.CentralCocycle
