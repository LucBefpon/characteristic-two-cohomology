import PhaseTwo.RepContraction

/-!
# Connected reduced stabilizers on all paired orbits

We first prove the assertion at the open normalizer and transport by
conjugacy. The final ideal statements concern the radicals of the
actual scheme-theoretic stabilizer equations.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.RootWeights CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.FixedVector CharTwo.Extension.Splitting
open CharTwo.Extension.Integration

open CharTwo.AstraSprint.Orbit

theorem borel_centralizer_connected (red : G.Reductive) (d : F.Data)
    {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P} (hn : F.Implements n w.toLinearMap)
    (hi : n⁻¹ = n) :
    G.Connected ((Subgroup.centralizer ({n} : Set (G.Point K)) ⊓ F.plus :
      Subgroup (G.Point K)) : Set (G.Point K)) := by
  let J := Subgroup.centralizer ({n} : Set (G.Point K)) ⊓ F.plus
  have he : J = neutral J := by
    apply le_antisymm _ (neutral_le J)
    intro b hb
    obtain ⟨t,ht,u,hu,rfl,hc,hu'⟩ := split_centralizer red d hn hb
    exact (neutral J).mul_mem (torus_in_component hn hi ht hc)
      (unipotent_in_component red d hn (action_involutive hn hi) hu hu')
  change G.Connected (J : Set (G.Point K))
  rw [he]
  exact neutral_connected J

theorem open_centralizer_connected (red : G.Reductive) (d : F.Data)
    {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P} (hn : F.Implements n w.toLinearMap)
    (hi : n⁻¹ = n) (ho : OpenAt F n) :
    G.Connected (Subgroup.centralizer ({n} : Set (G.Point K)) : Set (G.Point K)) := by
  apply connected_of_dense red (Hull.centralizer_closed _) F.positive.1.1
    (centralizer_product_dense red ho)
  exact subset_neutral inf_le_left (borel_centralizer_connected red d hn hi)
    (Subgroup.one_mem _)

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem conjugate_centralizer_connected {y n : G.Point K} (hy : IsConj y n)
    (hc : G.Connected (Subgroup.centralizer ({n} : Set (G.Point K)) : Set (G.Point K))) :
    G.Connected (Subgroup.centralizer ({y} : Set (G.Point K)) : Set (G.Point K)) := by
  obtain ⟨g,hg⟩ := isConj_iff.mp hy
  have he : (conjugate g).point n = y := by
    rw [conjugate_at,← hg]
    group
  have he' : (conjugate g⁻¹).point y = n := by rw [conjugate_at,inv_inv,hg]
  have hs : (fun x : G.Point K => (conjugate g).point x) ''
      (Subgroup.centralizer ({n} : Set (G.Point K)) : Set (G.Point K)) =
        (Subgroup.centralizer ({y} : Set (G.Point K)) : Set (G.Point K)) := by
    ext x
    constructor
    · rintro ⟨a,ha,rfl⟩
      have h := (Subgroup.mem_centralizer_singleton_iff.mp ha).map (conjugate g).point
      rw [he] at h
      exact Subgroup.mem_centralizer_singleton_iff.mpr h
    intro hx
    have h := (Subgroup.mem_centralizer_singleton_iff.mp hx).map (conjugate g⁻¹).point
    rw [he'] at h
    refine ⟨_,Subgroup.mem_centralizer_singleton_iff.mpr h,?_⟩
    change (conjugate g).point ((conjugate g⁻¹).point x) = x
    rw [conjugate_at,conjugate_at,inv_inv]
    group
  rw [← hs]
  exact hc.image (conjugate g)

theorem centralizer_connected (red : G.Reductive) {y : G.Point K} (hy : y ^ 2 = 1) :
    G.Connected (Subgroup.centralizer ({y} : Set (G.Point K)) : Set (G.Point K)) := by
  obtain ⟨_,⟨p⟩⟩ := G.scheme_pair_exists red
  obtain ⟨d⟩ := p.has_data red
  obtain ⟨n,hc,hi,ho,w,hn,_⟩ := exists_open_normalizer red d y hy
  exact conjugate_centralizer_connected hc (open_centralizer_connected red d hn hi ho)

theorem involution_stabilizer_connected (red : G.Reductive) {y : G.Point K} (hy : y ^ 2 = 1) :
    G.Connected ((G.involutionAction red.smooth).stabilizer
      (involutionEval y hy) : Set (G.Point K)) := by
  have he : (G.involutionAction red.smooth).stabilizer (involutionEval y hy) =
      Subgroup.centralizer ({y} : Set (G.Point K)) := by
    ext g
    rw [mem_involution_stabilizer_iff,Subgroup.mem_centralizer_singleton_iff,
      Commute,SemiconjBy,mul_inv_eq_iff_eq_mul]
  rw [he]
  exact centralizer_connected red hy

theorem cone_stabilizer_connected (red : G.Reductive) {x : G.lie} (hx : G.rsq x = 0) :
    G.Connected ((G.coneAction red.smooth).stabilizer (coneEval x hx) : Set (G.Point K)) := by
  let y := expPoint red ⟨x,hx⟩
  have he : (G.coneAction red.smooth).stabilizer (coneEval x hx) =
      (G.involutionAction red.smooth).stabilizer (involutionEval y.val y.property) := by
    ext g
    rw [mem_involution_stabilizer_iff,mem_cone_stabilizer_iff]
    exact (stabilizer_expPoint_eq red ⟨x,hx⟩ g).symm
  rw [he]
  exact involution_stabilizer_connected red y.property

theorem involution_stabilizer_prime (red : G.Reductive) {y : G.Point K} (hy : y ^ 2 = 1) :
    ((G.involutionAction red.smooth).schemeStabilizer
      (involutionEval y hy)).ideal.radical.IsPrime := by
  let := Algebra.FiniteType.isNoetherianRing K A
  rw [AlgebraAction.stabilizer_radical]
  exact (involution_stabilizer_connected red hy).prime

theorem cone_stabilizer_prime (red : G.Reductive) {x : G.lie} (hx : G.rsq x = 0) :
    ((G.coneAction red.smooth).schemeStabilizer (coneEval x hx)).ideal.radical.IsPrime := by
  let := Algebra.FiniteType.isNoetherianRing K A
  rw [AlgebraAction.stabilizer_radical]
  exact (cone_stabilizer_connected red hx).prime


end PhaseTwo.Rep
