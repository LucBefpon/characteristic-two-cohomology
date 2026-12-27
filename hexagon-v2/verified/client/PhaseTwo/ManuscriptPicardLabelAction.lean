import PhaseTwo.ManuscriptPicardLabelFlags
import PhaseTwo.ResidualRootNested

/-!
# Corollary 10.3, restriction of the normalizer action

Use the character lattice pullback along the composite to the ambient
group. The map can have both a kernel and finite cokernel. Its
intertwining property follows by evaluation on the prescribed tori.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Labels

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.AstraSprint.Orbit CharTwo.Extension.Integration
open _root_.PhaseTwo.DerivedCover _root_.PhaseTwo.Derived _root_.PhaseTwo.Rep
open _root_.PhaseTwo.Orbit
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 180000

variable {K A C : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing C] [Algebra K C] [Algebra.FiniteType K C]
    {Y : AffineGroup K A} {G : AffineGroup K C} {ρ : Y.Hom (Der G)}
    {F : Y.Flag} {H : G.Flag} {d : H.Data}

open _root_.PhaseTwo.Residual
variable {n : Y.Point K} {w : H.P ≃ₗ[ℤ] H.P} {v : F.P ≃ₗ[ℤ] F.P}
    {j : H.P →ₗ[ℤ] F.P}

omit [Algebra.FiniteType K A] [Algebra.FiniteType K C] [CharP K 2] in
theorem Aligned.pull (h : Aligned ρ F H) :
    ∃! j : H.P →ₗ[ℤ] F.P, Placed H j (project ρ) F.T := by
  apply H.T.laurent_map ((project ρ).point.comp F.T.τ)
  · exact fun c => F.T.regular ((project ρ).pull c)
  rintro _ ⟨t,rfl⟩
  exact (h.torus _).mp ⟨t,rfl⟩

theorem Aligned.push (h : Aligned ρ F H) (red : G.Reductive) (hρ : SchemeCover ρ)
    (hn : F.Implements n v.toLinearMap) :
    ∃ w : H.P ≃ₗ[ℤ] H.P, H.Implements ((project ρ).point n) w.toLinearMap := by
  have ht (t : G.Point K) : t ∈ H.T.τ.range ↔
      ((project ρ).point n)⁻¹ * t * (project ρ).point n ∈ H.T.τ.range := by
    obtain ⟨a,z,hz,rfl⟩ := split red hρ t
    have hzt := center_le_torus red H.T H.maximal hz
    rw [← mul_assoc, mul_assoc _ z,← Subgroup.mem_center_iff.mp hz ((project ρ).point n),
      ← mul_assoc,H.T.τ.range.mul_mem_cancel_right hzt,
      H.T.τ.range.mul_mem_cancel_right hzt,← map_inv,← map_mul,← map_mul,
      ← h.torus,← h.torus]
    exact normalize_torus hn _
  obtain ⟨w,hw,_⟩ := H.normalizer_action ht
  exact ⟨w,hw⟩

omit [Algebra.FiniteType K A] [Algebra.FiniteType K C] [CharP K 2] in
theorem action (hp : Placed H j (project ρ) F.T)
    (hn : F.Implements n v.toLinearMap)
    (hy : H.Implements ((project ρ).point n) w.toLinearMap) (a : H.P) :
    j (w a) = v (j a) := by
  by_contra hne
  obtain ⟨t,ht⟩ := Lattice.separate (K := K) hne
  obtain ⟨u,hu,hu'⟩ := hn t
  obtain ⟨z,hz,hz'⟩ := hy (pullPoints K j t)
  have he : pullPoints K j u = z := by
    apply H.T.injective
    rw [← hz,← hp t,← map_inv,← map_mul,← map_mul,hu,hp _]
  apply ht
  rw [← character_pull]
  exact (hz' a).trans ((by rw [← he,character_pull] :
    character a z = character (j a) u).trans (hu' (j a)).symm)


end PhaseTwo.ManuscriptPicard.Labels
