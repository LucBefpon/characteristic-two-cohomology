import PhaseTwo.RepCascade

/-!
# Matching the vectors of the embedded cascade

The Levi and ambient root parametrizations may be chosen independently.
The image of every negative Levi vector is a nonzero vector of the
corresponding ambient weight. A single torus element adjusts all
scalars simultaneously.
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
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry

variable {B : Type} [CommRing B] [Algebra K B] {L : AffineGroup K B} {FL : L.Flag}
    {dL : FL.Data} {ι : L.Hom G} {e : FL.P ≃ₗ[ℤ] F.P} {w : F.P ≃ₗ[ℤ] F.P}

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem embedded_weight (h : Matches ι e) {i : FL.P} {v : L.lie}
    (hv : FL.T.Weight i v) : F.T.Weight (e i) (ι.tangent v) := by
  intro t
  obtain ⟨s,rfl⟩ := Matches.onto e t
  rw [← h,← Hom.adjoint_map,hv,map_smul,character_pull,LinearEquiv.coe_coe,e.symm_apply_apply]

variable [Algebra.FiniteType K B]

omit [Algebra.FiniteType K A] in
theorem embedded_cascade (redL : L.Reductive) (hι : ι.ClosedImmersion)
    (h : RootPosition d ι dL e w) {p : d.RootGroups} (hs : p.RootSpaces)
    (r : dL.CascadeParameters) :
    ∃ t : TorusPoints K F.rank,
      ι.tangent r.X = localAd (F.T.τ t) (cascadeSumVec p (levi_cascade dL e)) := by
  have hv := r.negative redL
  have he (i : dL.cascade) : ∃ c : Kˣ, (c : K) • p.vectors (e i.val) = ι.tangent (r.E i) := by
    have hi := ((h.positive _).mp (dL.recursion.subset i.property)).1
    have hw := embedded_weight h.matches (hv i).2
    rw [map_neg] at hw
    obtain ⟨k,hk⟩ := hs.minus _ hi _ hw
    have hn : k ≠ 0 := fun hz => (hv i).1 (ι.inj_tangent hι (by rw [hk,hz,zero_smul,map_zero]))
    exact ⟨Units.mk0 k hn,by rw [p.vectors_eq hi]; exact hk.symm⟩
  choose c hc using he
  let b (a : FL.P) := if ha : a ∈ dL.cascade then c ⟨a,ha⟩ else 1
  obtain ⟨s,hs'⟩ := dL.recursion.torus_onto (fun i hi => (dL.reflection i hi).1)
    (fun i => (b i)⁻¹)
  let t := pullPoints K e.symm.toLinearMap s
  refine ⟨t,?_⟩
  rw [CascadeParameters.X,map_sum,cascadeSumVec,levi_cascade,Finset.sum_map]
  change _ = localAd (F.T.τ t) (∑ a ∈ dL.cascade, p.vectors (e a))
  rw [← Finset.sum_attach dL.cascade (fun a => p.vectors (e a)),Finset.attach_eq_univ,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := ((h.positive _).mp (dL.recursion.subset i.property)).1
  have hw : F.T.Weight (-(e i.val)) (p.vectors (e i.val)) := by
    rw [p.vectors_eq hi]
    exact (p.root _ hi).minus.vector_weight
  have ht : character (-(e i.val)) t = c i := by
    rw [character_neg,character_pull,LinearEquiv.coe_coe,e.symm_apply_apply,
      hs' i.val i.property,inv_inv]
    simp only [b,dite_eq_left i.property]
  rw [hw,ht,hc]


end PhaseTwo.Rep
