import PhaseTwo.CanonicalHomotopy
import PhaseTwo.CanonicalProjection

/-!
# Graded scalar extensions and support

The irrelevant ideal extends, so every torsion bound on a restricted
cochain is valid over the larger algebra. The two cochain maps preserve
both internal degrees and these bounds.
-/
namespace PhaseTwo.CanonicalField
noncomputable section
open CharTwo CharTwo.Canonical CharTwo.Bar
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K L R S : Type} [Field K] [Field L] [Algebra K L]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra L S]
    {e : R →+* S} (h : Scalar.Extends K L e)

structure Compatible (h : Scalar.Extends K L e)
    (U : IndexedAlgebra K R ℤ) (V : IndexedAlgebra L S ℤ) : Prop where
  base : ∀ {j : ℤ} {a}, a ∈ U.space j → e a ∈ V.space j
  part : ∀ (u : Module.Dual K L) {j : ℤ} {b}, b ∈ V.space j → h.part u b ∈ U.space j

variable {h}
variable {U : IndexedAlgebra K R ℤ} {V : IndexedAlgebra L S ℤ}
    {n m : ℕ} {i j : ℤ}
variable (p : Compatible h U V)
include p

theorem Compatible.span (b : S) (hb : b ∈ V.space j) :
    ∃ t : Finset (Scalar.Idx K L), ∃ v : Scalar.Idx K L → U.space j,
      ∑ i ∈ t, Scalar.basis K L i • e (v i) = b := by
  obtain ⟨t,ht⟩ := h.expand b
  exact ⟨t,fun i => ⟨_,p.part ((Scalar.basis K L).coord i) hb⟩,ht⟩

theorem Compatible.irrelevant_eq : Ideal.map e (irrelevant U) = irrelevant V := by
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro x ⟨q,hq,hx⟩
    exact Ideal.subset_span (show ∃ i, 0 < i ∧ e x ∈ V.space i from ⟨q,hq,p.base hx⟩)
  apply Ideal.span_le.mpr
  rintro b ⟨q,hq,hb⟩
  obtain ⟨t,u,ht⟩ := p.span b hb
  rw [← ht]
  apply Ideal.sum_mem
  intro i _
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem e
    (Ideal.subset_span (show ∃ j, 0 < j ∧ (u i).val ∈ U.space j from ⟨q,hq,(u i).property⟩)))

theorem Compatible.killed_iff {x : I L S n} :
    (∀ a ∈ (irrelevant V)^m, a • x = 0) ↔ ∀ a ∈ (irrelevant U)^m, e a • x = 0 := by
  let J := (LinearMap.toSpanSingleton S (I L S n) x).ker
  change (irrelevant V)^m ≤ J ↔ (irrelevant U)^m ≤ Ideal.comap e J
  rw [← p.irrelevant_eq,← Ideal.map_pow,Ideal.map_le_iff_le_comap]

theorem Compatible.up_torsion {x : I K R n} (hx : x ∈ torsion U n) :
    up h n x ∈ torsion V n := by
  obtain ⟨m,hm⟩ := hx
  exact ⟨m,p.killed_iff.mpr fun a ha => by rw [← (up h n).map_smulₛₗ,hm a ha,map_zero]⟩

theorem Compatible.down_torsion (u : Module.Dual K L) {x : I L S n} (hx : x ∈ torsion V n) :
    down h u n x ∈ torsion U n := by
  obtain ⟨m,hm⟩ := hx
  have hk := p.killed_iff.mp hm
  exact ⟨m,fun a ha => by rw [← down_mul,hk a ha,map_zero]⟩

theorem Compatible.up_degree {x : I K R n} (hx : x ∈ homogeneous U n j) :
    up h n x ∈ homogeneous V n j := by
  induction n generalizing j with
  | zero => exact p.base hx
  | succ n ih =>
    intro i b hb
    obtain ⟨t,v,ht⟩ := p.span b hb
    rw [← ht,map_sum]
    apply Submodule.sum_mem
    intro k _
    rw [map_smul,up_at]
    exact Submodule.smul_mem _ _ (ih ((homogeneous_succ U).mp hx _ _ (v k).property))

theorem Compatible.down_degree (u : Module.Dual K L) {x : I L S n} (hx : x ∈ homogeneous V n j) :
    down h u n x ∈ homogeneous U n j := by
  induction n generalizing j with
  | zero => exact p.part u hx
  | succ n ih =>
    intro i a ha
    rw [down_at]
    exact ih ((homogeneous_succ V).mp hx _ _ (p.base ha))

end
end PhaseTwo.CanonicalField
