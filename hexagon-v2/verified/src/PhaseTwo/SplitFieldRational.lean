import PhaseTwo.SplitFieldSupport
import PhaseTwo.SplitFieldMoments
import PhaseTwo.SeparablePointTower

/-! # A conjugate chart with prescribed coordinates over the separable part -/
namespace PhaseTwo.SplitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice PhaseTwo.SeparablePoint
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K L A : Type} [Field K] [Field L] [Algebra K L] [CommRing A] [Algebra K A]
variable {G : AffineGroup K A}

def DefinedOn (P : (G.extendField L).Flag) (a : A) (E : IntermediateField K L) : Prop :=
  ∃ (s : Finset P.P) (c : P.P → L), (∀ i ∈ s, c i ∈ E) ∧
    ∀ t, (P.T.τ t).eval (1 ⊗ₜ[K] a) = ∑ i ∈ s, c i * (character i t : L)

variable [Algebra.FiniteType K A] [CharP K 2] [CharP L 2] [IsAlgClosed L]

omit [CharP K 2] in
theorem rational (red : G.Reductive) (S : Finset A)
    {E : IntermediateField K L} [CharP E 2] (h : Pure E L) :
    ∃ P : (G.extendField L).Flag, ∀ a ∈ S, DefinedOn P a E := by
  classical
  let Y := G.extendField L
  obtain ⟨F⟩ := flag_existence L Y (red.extendField L)
  choose s v hv using (fun a : A => expansion F (1 ⊗ₜ[K] a))
  obtain ⟨z,hz,ho⟩ := SplitOpen.exists_moved (red.extendField L) F (S.biUnion s)
  obtain ⟨x,hx,hy⟩ := dense_over (E := E) h red hz
  obtain ⟨g,t,he,_,hi⟩ := ho x hx
  let P := (Isomorphism.inner g).moveFlag F
  refine ⟨P,fun a ha => ⟨s a,fun i => g.eval (v a i),?_,hv a g⟩⟩
  apply moments E h (α := fun i => (character i t : L))
    (hi.mono (show (↑(s a) : Set F.P) ⊆ ↑(S.biUnion s) from
      fun _ hi => Finset.mem_biUnion.mpr ⟨a,ha,hi⟩))
  intro n
  obtain ⟨k,hk⟩ := hy n a
  rw [he,← map_pow,hv] at hk
  simp only [character_power] at hk
  rw [← hk]
  exact k.property

theorem separable [Algebra.IsAlgebraic K L] (red : G.Reductive) (S : Finset A) :
    ∃ P : (G.extendField L).Flag, ∀ a ∈ S, DefinedOn P a (separableClosure K L) := by
  let := CharP.of_ringHom_of_ne_zero (algebraMap K (separableClosure K L)) 2 (by decide)
  exact rational red S pure

end
end PhaseTwo.SplitField
