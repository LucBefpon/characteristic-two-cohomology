import PhaseTwo.OrbitFieldChainHeight

/-! # Linear coefficients of geometric right-invariant squares -/

namespace PhaseTwo.OrbitFieldChain
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit
variable {L : Type} [Field L] [Algebra K L]
open Scalar


theorem right_extension {I : Ideal A} {a : A} (ha : a ∈ right G I) :
    incl K L A a ∈ right (G.extendField L) (I.map (incl K L A)) := by
  intro R _ _ g u hu
  let : Algebra K R := Algebra.compHom R (algebraMap K L)
  let : IsScalarTower K L R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let r := G.restrictPoint L R
  change (r (g*u)).eval a = (r g).eval a
  rw [map_mul]
  exact ha R (r g) (r u) (fun _ hb => hu (Ideal.mem_map_of_mem _ hb))

theorem relative_right_extension {I : Ideal A} {a : A} (ha : a ∈ relative (right G I)) :
    incl K L A a ∈ relative (right (G.extendField L) (I.map (incl K L A))) := by
  let i : A →ₐ[K] L ⊗[K] A := includeRight
  let T := right (G.extendField L) (I.map (incl K L A))
  have h : relative (right G I) ≤ ((relative T).restrictScalars K).comap i := by
    apply relative_le
    intro b hb
    change i (b^2) ∈ relative T
    rw [map_pow]
    exact square_mem (right_extension hb)
  exact h ha

variable [CharP K 2] [Algebra.FiniteType K A]
    {C : Type} [CommRing C] [Algebra L C] {j : B →+* C} (w : Extends K L j)
    {X : G.AlgebraAction B} {Y : (G.extendField L).AlgebraAction C}
    (hw : FieldTest.Compatible w X Y)
    {p : B →ₐ[K] K} {q : C →ₐ[L] L} (hp : ∀ b, q (j b) = algebraMap K L (p b))
include hw hp

theorem coefficient_invariant (hf : Full Y q) {z : L ⊗[K] A}
    (hz : z ∈ (G.extendField L).rightInvariants (Y.stabilizer q)) (u : L →ₗ[K] K) :
    (Extends.original K L A).part u (z^2) ∈ invariant X p := by
  obtain ⟨c,hc,e⟩ := hf z hz
  have hb := Equivariant.on_first (OrbitField.equivariant X p)
    (BarFunctor.part_first w X Y hw u hc)
  rw [first_eq_lie] at hb
  refine ⟨⟨res X p (w.part u c),hb⟩,?_⟩
  change pull X p (res X p (w.part u c)) = _
  rw [pull_res,← w.part_natural (Extends.original K L A) (X.orbitAt p) (Y.orbitAt q)
    (KernelField.orbit_apply w hw hp),e]


/-- Relative squares after scalar extension detect invariance even at
nonreduced points of the scalar extension of the ground reduction. -/
theorem geometric_right [CharP L 2] [IsAlgClosed L] (s : G.Smooth) (hf : Full Y q)
    (he : invariant X p ≤ relative (redRight X p)) :
    (G.extendField L).rightInvariants (Y.stabilizer q) ≤
      right (G.extendField L) ((X.schemeStabilizer p).ideal.radical.map (incl K L A)) := by
  intro z hz
  let T := right (G.extendField L) ((X.schemeStabilizer p).ideal.radical.map (incl K L A))
  have ht : z^2 ∈ relative T := by
    obtain ⟨t,ht⟩ := (Extends.original K L A).expand (z^2)
    rw [← ht]
    apply Subalgebra.sum_mem
    intro i _
    exact (relative T).smul_mem (relative_right_extension
      (he (coefficient_invariant w hw hp hf hz _))) _
  have hu : z^2 ∈ squareSet T := by
    rw [← relative_perfect (fun _ => PerfectRing.bijective_frobenius.surjective _) T]
    exact ht
  obtain ⟨u,hu,he⟩ := hu
  let := (G.extendField L).coordinate_char
  let := Smooth.reduced (G := G.extendField L) (s.extendField L)
  exact (show u = z from frobenius_inj (L ⊗[K] A) 2 he) ▸ hu

end
end PhaseTwo.OrbitFieldChain
