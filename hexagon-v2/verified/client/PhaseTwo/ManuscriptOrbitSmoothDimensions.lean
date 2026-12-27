import PhaseTwo.ManuscriptOrbitSmoothParity
import PhaseTwo.CReviewRanks
import CharTwo.VertexOrbit

/-!
# Dimensions on the full loci and the two residual groups

The dimensions of both residual varieties and both residual invariant
spectra are obtained using the longest element in an adapted chamber.
The dimension of the common affine factor accounts for the difference.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Smooth

open CharTwo CharTwo.Symbol Module
open _root_.PhaseTwo.Multiplicity _root_.PhaseTwo.Cone _root_.PhaseTwo.Chart
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K R B C : Type} [Field K] [CommRing R] [Algebra K R] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C]
    {m : Ideal R} {p : Ideal C}
    {x : R →ₐ[K] K} {y : B →ₐ[K] K} {z : C →ₐ[K] K}


open CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.OrbitRank
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.IntegrationDischarge CharTwo.ExtensionA204.FaceAndDoubleRees
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.Residual
open _root_.PhaseTwo.Interval _root_.PhaseTwo.Slice _root_.PhaseTwo.Span

variable {A : Type} [CommRing A] [Algebra K A] [CharP K 2] [IsAlgClosed K]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {red : G.Reductive}
    {a b : Null G} {t : GroupCoord red a →ₐ[K] K} {l : Coord a.property →ₐ[K] K}
open _root_.PhaseTwo.ManuscriptOrbit.Models CharTwo.Lattice
open CharTwo.Extension.Rigidity

variable {M : AffineGroup K B} {Q : AffineGroup K C} {D : M.Flag} {dM : D.Data}
    {V : Q.Flag} {dQ : V.Data} {j : V.P →ₗ[ℤ] F.P} {e : M.Hom G}
    {ρ : F.P →ₗ[ℤ] D.P} {hρ : Function.Surjective ρ}
    {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s} {hs : Function.Surjective π}

theorem dimensions (red : G.Reductive) (d : F.Data) :
    ringKrullDim G.Involutions = d.D ∧ ringKrullDim G.Cone = d.D ∧
    ringKrullDim G.T = d.D ∧ ringKrullDim G.FirstExt = d.D := by
  obtain ⟨r⟩ := d.cascadeParameters_exist red
  obtain ⟨_,_,_,ho⟩ := r.manuscript red
  obtain ⟨hi,hc,ht,he,_⟩ := ho.dimensions
  exact ⟨hi,hc,ht,he⟩

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem longest_count (d : F.Data) : r_w d.w₀ = d.r := by
  have ha : antiFixed d.w₀ = d.Γ := by
    ext x
    rw [mem_antiFixed,d.mem_Γ]
    exact ⟨fun h => by rw [h,neg_neg],fun h => neg_eq_iff_eq_neg.mp h.symm⟩
  unfold r_w Data.r
  rw [ha]

variable [Algebra.FiniteType K B] [Algebra.FiniteType K C]
    {m : M.Point K} {α : M.Hom Q} {y : G.Point K}
    {u : D.P ≃ₗ[ℤ] D.P} {v : V.P ≃ₗ[ℤ] V.P}

theorem residual_dimensions (red : G.Reductive) (redM : M.Reductive) (redQ : Q.Reductive)
    (hn : F.Implements n w.toLinearMap) (hi : n⁻¹ = n)
    (hy : F.Implements y d.w₀.toLinearMap) (hy' : y⁻¹ = y)
    (p : Plus F w n hρ) (b : FixedBase d w e dM ρ) (pr : Projected d w dQ j)
    (lab : Matched d w d.w₀ n y e α dM dQ ρ j m u v) :
    dM.D + (p_w d w + r_w w) = d.D ∧ dQ.D + (p_w d w + r_w w) = d.D := by
  have hw := weyl_of_normalizer red d hn hi
  have hv := weyl_of_normalizer red d hy hy'
  have hm := residual_longest red redM b hw hv lab.label.imp lab.nested lab.restriction
  have hq : v = dQ.w₀ := by
    apply Longest.unique redQ _ dQ.longest
    apply (dQ.longest_iff_signs redQ _).mpr
    refine ⟨⟨_,lab.quotient⟩,fun a ha => ?_⟩
    rw [pr.positive,map_neg,lab.projection]
    exact ((d.longest_iff_signs red _).mp d.longest).2 _ ((pr.positive _).mp ha)
  have hr := CReview.rank_add hn hi hy hy' hw hv pr lab
  have he := CReview.residual_r hn hi p pr lab
  rw [hm,hq,longest_count,longest_count] at he
  rw [hq,longest_count,longest_count] at hr
  obtain ⟨rank,_⟩ := root_structure K G red F d
  have h₁ := b.count p rank.support.signed
  have h₂ := pr.count rank.support.signed
  change dM.N + dM.r + _ = d.N + d.r ∧ dQ.N + dQ.r + _ = d.N + d.r
  omega

end PhaseTwo.ManuscriptOrbit.Smooth
