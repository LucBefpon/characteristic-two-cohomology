import PhaseTwo.ManuscriptNormalDerived
import PhaseTwo.ManuscriptEarlyHullSurjection

/-!
# A nonzero highest vector of the conductor

Clear the denominators of finitely many module generators, then take a
nonzero projected matrix coefficient of maximal height in the resulting
stable conductor. Both the multiplier and every product are downstairs.
-/
namespace PhaseTwo.ManuscriptIdeal
noncomputable section
open CharTwo CharTwo.Symbol CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.OrbitAndOrdinary CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.ManuscriptOrdinary
open _root_.PhaseTwo.ManuscriptNormal
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C} {i : B →ₐ[K] C}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {a b : F.P}

def conductor (i : B →ₐ[K] C) : Submodule K C where
  carrier := {c | ∀ z : C, c * z ∈ i.range}
  zero_mem' z := by rw [zero_mul]; exact i.range.zero_mem
  add_mem' ha hb z := by rw [add_mul]; exact i.range.add_mem (ha z) (hb z)
  smul_mem' a b hb z := by rw [smul_mul_assoc]; exact i.range.smul_mem (hb z) a

theorem clears (hi : Normalizes X Y i) (s : Finset C) :
    ∃ c : B, c ≠ 0 ∧ ∀ z ∈ s, i c * z ∈ i.range := by
  let := hi.domain
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,by simp⟩
  | @insert z s _ ih =>
    obtain ⟨b,hb,h⟩ := ih
    obtain ⟨a,u,hu,he⟩ := hi.birational z
    refine ⟨b*u,mul_ne_zero hb hu,fun y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact ⟨b*a,by rw [map_mul,map_mul,mul_assoc,mul_comm (i u),he]; rfl⟩
    rw [mul_comm b,map_mul,mul_assoc]
    exact i.range.mul_mem (show i u ∈ i.range from ⟨u,rfl⟩) (h y hy)

theorem nonzero (hi : Normalizes X Y i) : ∃ c ∈ conductor i, c ≠ 0 := by
  let := i.toAlgebra
  let : Module.Finite B C := hi.finite
  obtain ⟨s,hs⟩ := Module.Finite.fg_top (R := B) (M := C)
  obtain ⟨c,hc,h⟩ := clears hi s
  refine ⟨i c,?_,(map_ne_zero_iff i hi.injective).mpr hc⟩
  intro z
  have hz : z ∈ Submodule.span B (s : Set C) := by rw [hs];exact Submodule.mem_top
  induction hz using Submodule.span_induction with
  | mem _ hy => exact h _ hy
  | zero => rw [mul_zero];exact i.range.zero_mem
  | add _ _ _ _ ha hb => rw [mul_add]; exact i.range.add_mem ha hb
  | smul r z _ ih =>
    rw [mul_smul_comm, Algebra.smul_def]
    exact i.range.mul_mem (show i r ∈ i.range from ⟨r,rfl⟩) ih

theorem stable (hi : X.Equivariant Y i) :
    Symbol.Weights.Stable Y.rep.onPoints (conductor i) := by
  intro g c hc
  rw [act_rep]
  intro z
  obtain ⟨b,hb⟩ := hc (Y.act g⁻¹ z)
  change i b = c * Y.act g⁻¹ z at hb
  refine ⟨X.act g b,?_⟩
  change i (X.act g b) = _
  rw [← Equivariant.on_act hi,hb,map_mul,← AlgHom.comp_apply (Y.act g),← act_mul,
    mul_inv_cancel,act_one,AlgHom.id_apply]

end
end PhaseTwo.ManuscriptIdeal
