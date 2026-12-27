import PhaseTwo.OrbitFieldChainFrobenius
import CharTwo.CoverStabilizer

/-! # Augmentation ideals of rings of right invariants -/

namespace PhaseTwo.OrbitFieldChain
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit


/-- The fibre of the identity point for the affine map defined by U. -/
def cut (G : AffineGroup K A) (U : Subalgebra K A) : Ideal A :=
  Ideal.span (Set.range fun a : U => a.val - algebraMap K A (G.ε a.val))

theorem cut_mem {U : Subalgebra K A} {a : A} (ha : a ∈ U) :
    a - algebraMap K A (G.ε a) ∈ cut G U :=
  Ideal.subset_span (Set.mem_range_self (⟨a,ha⟩ : U))

theorem cut_le {U : Subalgebra K A} {I : Ideal A} :
    cut G U ≤ I ↔ ∀ a ∈ U, a - algebraMap K A (G.ε a) ∈ I := by
  constructor
  · exact fun h _ ha => h (cut_mem ha)
  intro h
  apply Ideal.span_le.mpr
  rintro _ ⟨a,rfl⟩
  exact h _ a.property

theorem cut_mono {U V : Subalgebra K A} (h : U ≤ V) : cut G U ≤ cut G V :=
  cut_le.mpr fun _ ha => cut_mem (h ha)

theorem cut_right (I : Ideal A) : cut G (right G I) ≤ I := by
  apply cut_le.mpr
  intro a ha
  let j : G.Point (A ⧸ I) := ⟨Ideal.Quotient.mkₐ K I⟩
  have e := ha (A ⧸ I) 1 j (fun _ hb => Ideal.Quotient.eq_zero_iff_mem.mpr hb)
  rw [one_mul,Point.one_eval] at e
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change j.eval (_ - _) = 0
  rw [map_sub,AlgHom.commutes,sub_eq_zero]
  exact e

/-- Right-invariant functions cut out the given reduced subgroup at the identity. -/
def Observed (H : Subgroup (G.Point K)) : Prop :=
  Hull.ideal H ≤ cut G (G.rightInvariants H)

theorem observed_row [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    [IsDomain A] [Algebra.FiniteType K B] {C : Type} [CommRing C] [Algebra K C]
    {X : G.AlgebraAction B} {p : B →ₐ[K] K} {f : C →ₐ[K] X.firstInvariants}
    {F : G.Flag} {D : ℕ} (s : G.Smooth) (h : X.OrbitRow p f F D) :
    Observed (X.stabilizer p) := by
  unfold Observed
  rw [← h.cover_stabilizer_ideal s,← h.right_eq]
  change Ideal.span (Set.range fun a : X.reducedRight p =>
    (X.coverAction p s).orbitAt (X.coverPoint p) a - algebraMap K A (X.coverPoint p a)) ≤ _
  rw [X.cover_orbit p s]
  exact le_rfl

end
end PhaseTwo.OrbitFieldChain
