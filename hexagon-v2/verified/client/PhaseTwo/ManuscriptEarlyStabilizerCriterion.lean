import PhaseTwo.ManuscriptEarlyStabilizerSlice

/-! # Character, square-zero and coroot conditions on the two factors -/

namespace PhaseTwo.Manuscript.Stabilizer
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    (red : G.Reductive) (r : d.CascadeParameters)

def annihilates (d : F.Data) (t : (Hull.scheme F.T.τ.range).Point R) : Prop :=
  ∀ i : ↥d.cascade, t.eval (F.T.characterCoord i.val) = 1

def alphaKernel (c : ↥d.cascade → R) : Prop :=
  (∀ i, c i ^ 2 = 0) ∧ (∑ i, c i • G.scalarLie R (r.root i).corootTangent) = 0

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem phase_one (t : (Hull.scheme F.T.τ.range).Point R) (i : ↥d.cascade) :
    phase t i = 1 ↔ t.eval (F.T.characterCoord i.val) = 1 := by
  have h : phase t i * t.eval (F.T.characterCoord i.val) = 1 := by
    rw [phase,← map_mul,← F.T.characterCoord_add,neg_add_cancel,F.T.characterCoord_zero,map_one]
  constructor
  · intro he
    rwa [he,one_mul] at h
  · intro he
    rwa [he,mul_one] at h

include red
theorem detect (c : ↥d.cascade → R) (t : (Hull.scheme F.T.τ.range).Point R)
    (he : action (upper r c * (Hull.incl _).point t) (G.scalarLie R (∑ i, r.E i)) =
      G.scalarLie R (∑ i, r.E i)) :
    annihilates d t ∧ ∀ i, c i ^ 2 = 0 := by
  have hz (ℓ : Module.Dual K R) :
      row r (fun i => ℓ (phase t i - 1)) (fun i => ℓ (phase t i * c i))
        (fun i => ℓ (phase t i * c i ^ 2)) = 0 := by
    apply Subtype.ext
    apply Dual.ext
    intro a
    rw [← row_slice red r c t ℓ a,he,sub_self,map_zero]
    rfl
  have hphase (i : ↥d.cascade) : phase t i = 1 := by
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff K _).mp
    intro ℓ
    have h := congrArg (d.weightProj (-i.val)) (hz ℓ)
    rw [row_negative red,map_zero] at h
    exact (smul_eq_zero.mp h).resolve_right (r.negative red i).1
  refine ⟨fun i => (phase_one t i).mp (hphase i),fun i => ?_⟩
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro ℓ
  have h := congrArg (d.weightProj i.val) (hz ℓ)
  rw [row_positive red,map_zero,hphase,one_mul] at h
  exact (smul_eq_zero.mp h).resolve_right (upper_ne red r i)

theorem criterion (c : ↥d.cascade → R) (t : (Hull.scheme F.T.τ.range).Point R) :
    action (upper r c * (Hull.incl _).point t) (G.scalarLie R (∑ i, r.E i)) =
      G.scalarLie R (∑ i, r.E i) ↔ annihilates d t ∧ alphaKernel r c := by
  have h (ht : annihilates d t) (hc : ∀ i, c i ^ 2 = 0) :
      action (upper r c * (Hull.incl _).point t) (G.scalarLie R (∑ i, r.E i)) =
      G.scalarLie R (∑ i, r.E i) ↔ (∑ i, c i • G.scalarLie R (r.root i).corootTangent) = 0 := by
    have hp (i : ↥d.cascade) : t.eval (F.T.characterCoord (-i.val)) = 1 :=
      (phase_one t i).mpr (ht i)
    rw [upper_torus_action red]
    simp only [hp,one_smul,hc,zero_smul,add_zero,Finset.sum_add_distrib]
    change _ = scalar R (∑ i, r.E i) ↔ _
    rw [map_sum]
    exact add_eq_left
  constructor
  · intro he
    obtain ⟨ht,hc⟩ := detect red r c t he
    exact ⟨ht,hc,(h ht hc).mp he⟩
  rintro ⟨ht,hc,hlin⟩
  exact (h ht hc).mpr hlin

end
end PhaseTwo.Manuscript.Stabilizer
