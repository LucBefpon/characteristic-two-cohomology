import PhaseTwo.RootLineParameters

/-! # The point and tangent rationality loci of every root arc agree -/
namespace PhaseTwo.RootLine
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.Lattice CharTwo.AstraSprint Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 720000
open HeightConjugate

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {L : Type} [Field L] [Algebra K L]
    [CharP K 2] [CharP L 2] [IsAlgClosed L] [Algebra.FiniteType K A]
    (red : G.Reductive) {F : (G.extendField L).Flag} {σ : (splitTorus K F.rank).Hom G}
    (hs : ∀ t, (σ.scalarExtension L).point (UpperField.parameter K t) = F.T.τ t)
    (a : F.P) (ha : a ≠ 0) (c : (G.extendField L).Arc L) (hc : c.tangent ≠ 0)
    (hw : ∀ t x, F.T.τ t * c.specialize x * (F.T.τ t)⁻¹ = c.specialize ((character a t : L) * x))

include red hs ha hc hw

/-- Both rationality loci are the same one-dimensional K-subspace of L. -/
theorem parameters :
    ∃ t : Lˣ, ∀ u : L, List.TFAE [
      ∃ g : G.Point K, c.specialize u = extendPoint L g,
      ∃ v : G.lie, u • c.tangent = KernelField.vector L v,
      ∃ s : K, u = (t : L) * algebraMap K L s] := by
  obtain ⟨t,z,φ,hz,ht,_,hφ,he⟩ := normalized red hs a ha c hc hw
  refine ⟨t,fun u => ?_⟩
  obtain ⟨b,rfl⟩ : ∃ b : L, u = (t : L) * b := ⟨_,(mul_inv_cancel_left₀ t.ne_zero u).symm⟩
  have hb : (∃ s : K, (t : L) * b = (t : L) * algebraMap K L s) ↔
      b ∈ (algebraMap K L).range :=
    ⟨fun ⟨s,h⟩ => ⟨s,(mul_left_cancel₀ t.ne_zero h).symm⟩,
      fun ⟨s,h⟩ => ⟨s,congrArg ((t : L) * ·) h.symm⟩⟩
  tfae_have 1 ↔ 3 := by
    rw [hb,← closed_parameter φ hφ,← he]
    exact exists_congr fun g => ((G.restrictPoint L L).injective.eq_iff).symm.trans
      (by rw [extendPoint_eq])
  tfae_have 2 ↔ 3 := by
    rw [hb,← vector_parameter z.val hz,← ht,mul_comm (t : L),mul_smul]
  tfae_finish

theorem rational_iff (u : L) :
    (∃ g : G.Point K, c.specialize u = extendPoint L g) ↔
      ∃ v : G.lie, u • c.tangent = KernelField.vector L v := by
  obtain ⟨_,h⟩ := parameters red hs a ha c hc hw
  exact (h u).out 1 2

theorem injective : Function.Injective c.specialize := by
  obtain ⟨t,_,φ,_,_,_,hφ,he⟩ := normalized red hs a ha c hc hw
  intro u v huv
  obtain ⟨a₁,rfl⟩ : ∃ b : L, u = (t : L) * b := ⟨_,(mul_inv_cancel_left₀ t.ne_zero u).symm⟩
  obtain ⟨a₂,rfl⟩ : ∃ b : L, v = (t : L) * b := ⟨_,(mul_inv_cancel_left₀ t.ne_zero v).symm⟩
  have h := congrArg (G.restrictPoint L L) huv
  rw [he,he] at h
  have hp := hφ.injective h
  have e := congrArg (fun p : (additiveLine K).Point L => p.eval X) hp
  change aeval a₁ X = aeval a₂ X at e
  rw [aeval_X,aeval_X] at e
  rw [e]

theorem rational_nontrivial :
    ∃ (t : Lˣ) (z : G.Point K), z ≠ 1 ∧ c.specialize (t : L) = extendPoint L z := by
  obtain ⟨t,z,he⟩ := RootField.rational red hs a ha c hc hw
  refine ⟨t,z,fun hn => t.ne_zero (injective red hs a ha c hc hw ?_),he⟩
  rw [c.specialize_zero,he,hn,extendPoint,base_one,map_one]

end
end PhaseTwo.RootLine

