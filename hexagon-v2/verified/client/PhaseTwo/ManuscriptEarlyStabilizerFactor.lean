import PhaseTwo.ManuscriptEarlyStabilizerDifferential
import CharTwo.GeoConjugation
import CharTwo.VertexSchemeRetraction

/-! # A nilpotent congruence bound after taking the torus component -/

namespace PhaseTwo.Manuscript.Stabilizer
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

open CharTwo.Highest CharTwo.Geometric

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    (red : G.Reductive) (F : G.Flag) (d : F.Data)
include red

theorem rising_plus : F.T.rising d.twiceRho ≤ F.plus := by
  rw [(d.halves red).1]
  exact F.T.rising_half _

theorem rising_torus {u : G.Point R} (hu : u ∈ points (F.T.rising d.twiceRho) R)
    (ht : u ∈ points F.T.τ.range R) : u = 1 := by
  obtain ⟨b,hb⟩ := hu
  obtain ⟨t,rfl⟩ := ht
  have he : (Hull.along (rising_plus red F d)).point b =
      (Hull.along (torus_le_plus F)).point t := Hull.point_inj F.plus hb
  have h := Torus.projection_rising (d.halves red).1 (rising_plus red F d) b
  rw [he,Torus.projection_torus] at h
  rw [h,map_one]

theorem factor (x : G.Point R) (hx : x ∈ points F.plus R) :
    ∃ (u : G.Point R) (t : (Hull.scheme F.T.τ.range).Point R),
      u ∈ points (F.T.rising d.twiceRho) R ∧ x = u * (Hull.incl _).point t := by
  obtain ⟨b,rfl⟩ := hx
  let t := (Torus.schemeProjection (d.halves red).1).point b
  let y := (Hull.incl _).point t
  refine ⟨(Hull.incl F.plus).point b * y⁻¹,t,?_,(inv_mul_cancel_right _ _).symm⟩
  rw [points,Hull.points]
  have h := (Torus.projection_part (d.halves red).1 b⁻¹).inv
  rw [mul_inv_rev,inv_inv,map_inv,inv_inv,map_inv,map_inv] at h
  exact h

variable (r : d.CascadeParameters)
theorem reduced (x : G.Point R) (hx : x ∈ points F.plus R)
    (he : action x (G.scalarLie R (∑ i, r.E i)) = G.scalarLie R (∑ i, r.E i)) :
    reduce (nilradical R) x ∈ points F.T.τ.range (R ⧸ nilradical R) := by
  have ht := (scheme_test x _).mpr he
  let S := G.adjoint.schemeStabilizer (G.model.atVector (∑ i, r.E i))
  have hker : Hull.ideal F.plus ⊔ S.ideal ≤ RingHom.ker x.eval.toRingHom :=
    sup_le ((Hull.points F.plus x).mp hx) ((S.test R x).mp ht)
  apply hull_mono (T₀_le_torus d)
  rw [points,Hull.points]
  intro a ha
  change a ∈ Hull.ideal (T₀ d) at ha
  rw [← borel_inter_stabilizer_X_radical red F d (r.negative red)] at ha
  obtain ⟨n,hn⟩ := ha
  change Ideal.Quotient.mk (nilradical R) (x.eval a) = 0
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact show IsNilpotent (x.eval a) from ⟨n,by rw [← map_pow]; exact hker hn⟩

theorem near_torus {u : G.Point R} (t : (Hull.scheme F.T.τ.range).Point R)
    (hu : u ∈ points (F.T.rising d.twiceRho) R)
    (he : action (u * (Hull.incl _).point t) (G.scalarLie R (∑ i, r.E i)) =
      G.scalarLie R (∑ i, r.E i)) :
    ∃ I : Ideal R, (∃ m : ℕ, I^(2^m : ℕ) = ⊥) ∧ reduce I u = 1 := by
  let J := nilradical R
  have hx := (points F.plus R).mul_mem (hull_mono (rising_plus red F d) hu)
    (torus_plus F (show (Hull.incl _).point t ∈ points F.T.τ.range R from ⟨_,rfl⟩))
  have ht := reduced red F d r _ hx he
  rw [map_mul] at ht
  have hy : reduce J ((Hull.incl _).point t) ∈ points F.T.τ.range (R ⧸ J) :=
    ⟨reduce J t,rfl⟩
  have hu' : reduce J u ∈ points (F.T.rising d.twiceRho) (R ⧸ J) := by
    obtain ⟨b,rfl⟩ := hu
    exact ⟨reduce J b,rfl⟩
  have h := rising_torus red F d hu' ((Subgroup.mul_mem_cancel_right _ hy).mp ht)
  obtain ⟨I,_,hn,hI⟩ := finite_differences (h.trans (map_one _).symm)
  exact ⟨I,hn,hI.trans (map_one _)⟩

end
end PhaseTwo.Manuscript.Stabilizer
