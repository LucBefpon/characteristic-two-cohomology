import PhaseTwo.ManuscriptTransferLift
import PhaseTwo.ManuscriptIdealConductor

/-!
# The conductor contains a unit at the identity

Apply the approximation argument to fractions representing a finite
set of module generators of the normalization.
-/
namespace PhaseTwo.ManuscriptTransfer
noncomputable section
open CharTwo CharTwo.Symbol CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.TheoremD
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {G : AffineGroup K A}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C} {i : B →ₐ[K] C}


open _root_.PhaseTwo.ManuscriptIdeal

def conductorIdeal (i : B →ₐ[K] C) : Ideal B where
  carrier := {u | i u ∈ conductor i}
  zero_mem' := by change i 0 ∈ conductor i; rw [map_zero];exact Submodule.zero_mem _
  add_mem' {u v} hu hv := by
    change i (u+v) ∈ conductor i
    rw [map_add]
    exact Submodule.add_mem _ hu hv
  smul_mem' a u hu z := by
    rw [smul_eq_mul,map_mul,mul_assoc]
    exact i.range.mul_mem ⟨a,rfl⟩ (hu z)

theorem conductor_stable (he : X.Equivariant Y i) :
    ∀ g : G.Point K, ∀ u ∈ conductorIdeal i, X.act g u ∈ conductorIdeal i := by
  intro g u hu
  change i (X.act g u) ∈ conductor i
  rw [← Equivariant.on_act he,← Y.act_rep]
  exact ManuscriptIdeal.stable he g _ hu

variable [CharP K 2] [IsNoetherianRing B]
    {m : Ideal B} [IsDomain (Gr (adic m))] [IsIntegrallyClosed (Gr (adic m))]

theorem local_clear (hi : Normalizes X Y i) (z : C) :
    ∃ u : B, 1-u ∈ m ∧ i u * z ∈ i.range := by
  let := hi.target
  obtain ⟨a,c,hc,he⟩ := hi.birational z
  obtain ⟨b,hb⟩ := hi.squares z
  change i b = z^2 at hb
  have h : a^2 = c^2*b := by
    apply hi.injective
    rw [map_pow,← he,mul_pow,map_mul,map_pow,hb,mul_comm]
  obtain ⟨u,hu,r,hr⟩ := clear K (m := m) h
  refine ⟨u,hu,r,?_⟩
  change i r = _
  apply mul_left_cancel₀ ((map_ne_zero_iff i hi.injective).mpr hc)
  rw [← map_mul,← hr,map_mul,← he]
  ac_rfl

theorem local_finite (hi : Normalizes X Y i) (s : Finset C) :
    ∃ u : B, 1-u ∈ m ∧ ∀ z ∈ s, i u * z ∈ i.range := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by rw [sub_self];exact m.zero_mem,by simp⟩
  | @insert z s _ ih =>
    obtain ⟨u,hu,hs⟩ := ih
    obtain ⟨v,hv,hz⟩ := local_clear (m := m) hi z
    refine ⟨u*v,?_,fun y hy => ?_⟩
    · rw [show 1-u*v = 1-u+u*(1-v) by ring]
      exact m.add_mem hu (Ideal.mul_mem_left m u hv)
    rcases Finset.mem_insert.mp hy with rfl|h
    · rw [map_mul,mul_assoc]
      exact i.range.mul_mem ⟨u,rfl⟩ hz
    rw [mul_comm u v,map_mul,mul_assoc]
    exact i.range.mul_mem ⟨v,rfl⟩ (hs y h)

theorem local_conductor (hi : Normalizes X Y i) :
    ∃ u ∈ conductorIdeal i, 1-u ∈ m := by
  let := i.toAlgebra
  let : Module.Finite B C := hi.finite
  obtain ⟨s,hs⟩ := Module.Finite.fg_top (R := B) (M := C)
  obtain ⟨u,hu,h⟩ := local_finite (m := m) hi s
  refine ⟨u,?_,hu⟩
  intro z
  have hz : z ∈ Submodule.span B (s : Set C) := by rw [hs];exact Submodule.mem_top
  induction hz using Submodule.span_induction with
  | mem _ hy => exact h _ hy
  | zero => rw [mul_zero]; exact i.range.zero_mem
  | add _ _ _ _ ha hb => rw [mul_add]; exact i.range.add_mem ha hb
  | smul a y _ ih =>
    rw [mul_smul_comm,Algebra.smul_def]
    exact i.range.mul_mem ⟨a,rfl⟩ ih

end
end PhaseTwo.ManuscriptTransfer
