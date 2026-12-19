import CharTwo.VertexTorusTransport
import CharTwo.SymbolTorusConjugate

/-!
# Conjugacy inside stabilizers

Use the uniform centralizer exponent on the neutral component
of any closed stabilizer. The torus and its conjugate both belong
to that component by connectedness.
-/

noncomputable section
namespace CharTwo.AffineGroup.Torus

set_option autoImplicit false

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A} {r s : ℕ}
    {T : G.Torus r} {S : G.Torus s} {H : Subgroup (G.Point K)}

theorem MaximalIn.conjugacy (h : T.MaximalIn H) (k : S.MaximalIn H)
    (sm : G.Smooth) (hH : G.Closed (H : Set (G.Point K))) (hc : G.Connected (H : Set (G.Point K))) :
    ∃ g ∈ H, ∀ x, x ∈ T.τ.range ↔ g⁻¹*x*g ∈ S.τ.range :=
  T.conjugacy sm S hH hc h.le k.le (h.powerBound (G.separating_of_smooth sm) hH)
    (k.powerBound (G.separating_of_smooth sm) hH)

theorem adjust (T : G.Torus r) (sm : G.Smooth) (h : T.Maximal) : T.Adjust := by
  intro B hb ht g hg
  have ht' : T.τ.range ≤ neutral B :=
    subset_neutral ht T.connected_points T.τ.range.one_mem
  have hg' : (T.moved g).τ.range ≤ neutral B :=
    subset_neutral (T.moved_le g hg) (T.moved g).connected_points (T.moved g).τ.range.one_mem
  obtain ⟨k,hk,hk'⟩ := (maximalIn (moved_maximal h g) hg').conjugacy (maximalIn h ht')
    sm (neutral_closed hb) (neutral_connected B)
  refine ⟨k,neutral_le _ hk,Subgroup.mem_normalizer_iff''.mpr fun t => ?_⟩
  rw [T.moved_mem g t,hk',mul_inv_rev]
  simp only [mul_assoc]

end CharTwo.AffineGroup.Torus
