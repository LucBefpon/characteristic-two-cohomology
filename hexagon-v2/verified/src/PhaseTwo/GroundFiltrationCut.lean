import PhaseTwo.GroundFiltrationStep

/-! # Pulling the partial sums of a split layer back to its ambient module -/

namespace PhaseTwo.GroundFiltration
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
variable {K A M L N : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {G : AffineGroup K A} [Field L] [Algebra K L]
    [IsAlgClosed L] [AddCommGroup N] [Module L N]
    {V : G.frobeniusTwist.Representation M} {Z : (G.extendField L).Representation N}
    {F : (G.extendField L).Flag} {d : F.Data}
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
open GroundSection HeightKernel
variable {P Q T : Submodule K M} {μ : F.P}
variable {a : Pair V P Q} {m : ℤ} {c : F.P → ℕ} (s : Split d a.layer m c)
namespace Split
open scoped Classical


def rows : Q →ₗ[K] Block d s.support c :=
  s.e.toLinearMap.comp (HeightKernel.project P Q)

theorem rows_onto : Function.Surjective s.rows :=
  s.e.surjective.comp (HeightKernel.project_onto P Q)

theorem rows_zero (x : Q) : s.rows x = 0 ↔ x.val ∈ P := by
  exact (map_eq_zero_iff _ s.e.injective).trans (HeightKernel.project_zero x)

theorem rows_action (j : Index s.support c) (u : G.frobeniusTwist.Dual) (x : Q) :
    (s.rows (a.level.action u x) j).val =
      G.frobeniusTwist.leftRegular.rep.action u (s.rows x j).val := by
  have he := (Bar.FiniteGroup.intertwines_all _ _ _).mp
    ((Representation.intertwines_test _ _ _).mpr (s.equivariant j))
  exact (congrArg (fun y => (s.e y j).val) (a.act_project u x).symm).trans (he u _).symm

def cut (U : Finset (Index s.support c)) : Submodule K M where
  carrier := {x | ∃ hx : x ∈ Q, ∀ j ∉ U, s.rows ⟨x,hx⟩ j = 0}
  zero_mem' := ⟨Q.zero_mem,fun j _ => congrFun (map_zero s.rows) j⟩
  add_mem' := by
    rintro x y ⟨hx,ha⟩ ⟨hy,hb⟩
    refine ⟨Q.add_mem hx hy,fun j hj => ?_⟩
    change s.rows (⟨x,hx⟩ + ⟨y,hy⟩) j = 0
    rw [map_add,Pi.add_apply,ha j hj,hb j hj,zero_add]
  smul_mem' := by
    rintro b x ⟨hx,ha⟩
    refine ⟨Q.smul_mem b hx,fun j hj => ?_⟩
    change s.rows (b • (⟨x,hx⟩ : Q)) j = 0
    rw [map_smul,Pi.smul_apply,ha j hj,smul_zero]

theorem cut_le (U : Finset (Index s.support c)) : s.cut U ≤ Q := fun _ hx => hx.choose

theorem cut_mono {U W : Finset (Index s.support c)} (h : U ⊆ W) : s.cut U ≤ s.cut W := by
  rintro x ⟨hx,ha⟩
  exact ⟨hx,fun j hj => ha j (fun hu => hj (h hu))⟩

theorem cut_empty (hle : P ≤ Q) : s.cut ∅ = P := by
  apply le_antisymm
  · rintro x ⟨hx,hz⟩
    exact (s.rows_zero ⟨x,hx⟩).mp (funext fun j => hz _ (Finset.notMem_empty j))
  intro x hx
  exact ⟨hle hx,fun j _ => congrFun ((s.rows_zero ⟨x,hle hx⟩).mpr hx) j⟩

theorem cut_all : s.cut Finset.univ = Q :=
  le_antisymm (s.cut_le _) (fun _ hx => ⟨hx,fun j hj => (hj (Finset.mem_univ j)).elim⟩)

theorem cut_stable (U : Finset (Index s.support c)) : V.CoeffStable (s.cut U) := by
  rintro u x ⟨hx,ha⟩
  let y : Q := ⟨x,hx⟩
  rw [← a.act_level u y]
  refine ⟨(a.level.action u y).property,fun j hj => ?_⟩
  apply Subtype.ext
  rw [s.rows_action j u y]
  change G.frobeniusTwist.leftRegular.rep.action u (s.rows ⟨x,hx⟩ j).val = 0
  rw [ha j hj,Submodule.coe_zero,map_zero]

end Split

end
end PhaseTwo.GroundFiltration
