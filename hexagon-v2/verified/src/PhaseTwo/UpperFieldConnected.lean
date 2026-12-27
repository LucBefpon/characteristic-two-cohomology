import PhaseTwo.UpperFieldFixedGround

/-!
# Connectedness after field extension, using the coefficient ideal

For an idempotent e over L the ideal generated over K by all its
coefficients is its own square. Finite generation gives an idempotent
generator. The counit detects whether it can be one.
-/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 590000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {H : AffineGroup K B}

variable {C : Type} [CommRing C] [Algebra K C] {D : AffineGroup K C}
    {v : H.Hom G} {f : D.Hom G}
variable {L : Type} [Field L] [Algebra K L] [Algebra.FiniteType K A]

theorem connected_zero (h : G.SchemeConnected) {e : L ⊗[K] A} (he : IsIdempotentElem e)
    (hε : (G.extendField L).ε e = 0) : e = 0 := by
  let b := Scalar.Extends.original K L A
  let I := Ideal.span (Set.range (fun u : L →ₗ[K] K => b.part u e))
  have hi (u : L →ₗ[K] K) : b.part u e ∈ I := Ideal.subset_span ⟨u,rfl⟩
  have hi' : I ≤ I * I := by
    have hm : e ∈ I.map (Scalar.incl K L A) := (b.mem_map e).mpr hi
    have hm' : e ∈ (I*I).map (Scalar.incl K L A) := by
      rw [Ideal.map_mul,← he.eq]
      exact Ideal.mul_mem_mul hm hm
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨u,rfl⟩
    exact (b.mem_map e).mp hm' u
  have hc : I ≤ RingHom.ker G.ε.toRingHom := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨u,rfl⟩
    change G.ε (b.part u e) = 0
    rw [← b.part_natural (Scalar.Extends.field K L) G.ε (G.extendField L).ε (G.extendField_ε L),
      hε,map_zero]
  let := Algebra.FiniteType.isNoetherianRing K A
  obtain ⟨c,hc',hm⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul I I
    (Ideal.fg_of_isNoetherianRing I) hi'
  rcases h c (hm c hc') with rfl|rfl
  · apply b.part_separates
    intro u
    have hz : (0:A) * b.part u e = b.part u e := hm _ (hi u)
    rw [← hz,zero_mul,map_zero]
  have hx : G.ε 1 = 0 := hc hc'
  exact (one_ne_zero ((map_one G.ε).symm.trans hx)).elim

theorem connected_scalar (h : G.SchemeConnected) : (G.extendField L).SchemeConnected := by
  intro e he
  rcases (he.map (G.extendField L).ε).eq_zero_or_one with h'|h'
  · exact Or.inl (connected_zero h he h')
  exact Or.inr (sub_eq_zero.mp (connected_zero h he.one_sub (by
    rw [map_sub,map_one,h',sub_self]))).symm

end PhaseTwo.UpperField
