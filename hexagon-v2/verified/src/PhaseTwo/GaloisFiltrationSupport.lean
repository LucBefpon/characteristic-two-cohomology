import PhaseTwo.GaloisFiltrationCut

/-! # Only finitely many orbit summands occur in a fixed bidegree -/

noncomputable section
namespace PhaseTwo.GaloisFiltration
open CharTwo CharTwo.AffineGroup CohomologyHeight HeightKernel
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 580000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {H : AffineGroup K A} {U : Increasing K R} {X : H.AlgebraAction R}
    {Y : H.AlgebraAction U.Gr} {D : ℕ → Submodule K R}
    {E I : Type} [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
variable (b : Basis U X Y D) (r : Columns U Y D E I)

include b in
theorem Columns.cover (q : ℕ) (m : ℤ) :
    ∃ S : Finset r.s.Index, r.cut q m S = level U D q m ∧
      ∀ a ∈ S, r.degree a = q ∧ r.height a = m := by
  classical
  let T := level U D q m
  let : Module.Finite K T := b.level_finite q m
  obtain ⟨n,t,ht⟩ := Module.Finite.exists_fin (R := K) (M := T)
  let x (i : Fin n) : U.space m := ⟨(t i).val,(t i).property.2⟩
  let v (i : Fin n) := U.term m (x i)
  let S (i : Fin n) := (r.s.projection_finite (v i)).toFinset
  let J := Finset.univ.biUnion S
  refine ⟨J,le_antisymm (r.cut_le q m J) ?_,?_⟩
  · have he : (⊤ : Submodule K T) ≤ (r.cut q m J).comap T.subtype := by
      rw [← ht]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      refine ⟨(t i).property.1,(t i).property.2,fun a ha => ?_⟩
      exact Classical.byContradiction fun hz => ha (Finset.mem_biUnion.mpr
        ⟨i,Finset.mem_univ i,(Set.Finite.mem_toFinset (r.s.projection_finite (v i))).mpr hz⟩)
    exact fun y hy => he (show (⟨y,hy⟩ : T) ∈ (⊤ : Submodule K T) from Submodule.mem_top)
  intro a ha
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp ha
  exact r.detect (x := x i) (t i).property.1
    ((Set.Finite.mem_toFinset (r.s.projection_finite (v i))).mp hi)

end PhaseTwo.GaloisFiltration
