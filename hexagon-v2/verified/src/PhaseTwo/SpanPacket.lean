import PhaseTwo.SpanJoint
import PhaseTwo.RepRank

/-! # One common ambient cascade for both members of the orbit pair -/

namespace PhaseTwo.Span
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open CharTwo.PhaseTwo.AC

open CharTwo.AstraSprint.Orbit PhaseTwo.Orbit CharTwo.AffineGroup.OrbitRank
open PhaseTwo.Rep
variable {W : Submodule K G.lie} {x : Null G} {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
open CharTwo.Extension.OrbitGeometry


structure Packet (red : G.Reductive) (d : F.Data) (x : Null G) where
  p : d.RootGroups
  spaces : p.RootSpaces
  w : F.P ≃ₗ[ℤ] F.P
  C : Finset F.P
  cascade : InvolutionCascade d w C
  group : IsConj (expPoint red x).val (cascadeLift p cascade.sub)
  lie : ∃ g : G.Point K, x.val = localAd g (cascadeSumVec p C)

theorem packet (red : G.Reductive) (d : F.Data) (x : Null G) : Nonempty (Packet red d x) := by
  let := red.domain
  obtain ⟨A',hA,a,f,L,redL,ι,hι,FL,dL,r,e,w,⟨g,hg⟩,hc,h,hn,_⟩ :=
    lie_representative_at red d x
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  obtain ⟨rankL,_⟩ := root_structure K L redL FL dL
  let p := rank.rootGroups hd
  have hs : p.RootSpaces := rank.spaces hd
  have hC := cascade_push h
    (InvolutionCascade.of_w₀ rankL.support.signed (dL.orbit_expansion redL).1)
  obtain ⟨t,ht⟩ := embedded_cascade redL hι.1 h hs r
  have hi : (ι.point r.n : G.Point K) ^ 2 = 1 := by
    rw [← map_pow,(r.manuscript redL).1,map_one]
  obtain ⟨hk,hm⟩ := cascadeLift_spec hs hd hC
  exact ⟨⟨p,hs,w,_,hC,hc.trans (conjugate_lifts red d hn hm
    (inv_eq_of_mul_eq_one_right (by rwa [← sq])) (inv_eq_of_mul_eq_one_right (by rwa [← sq]))),
    ⟨g * F.T.τ t,by rw [hg,ht,localAd_mul]⟩⟩⟩

variable {red : G.Reductive} (P : Packet red d x)

theorem Packet.sum_mem : cascadeSumVec P.p P.C ∈ orbitSpan x.val := by
  obtain ⟨g,hg⟩ := P.lie
  have h := orbit_stable x.val g⁻¹ (orbit_mem x.val)
  have h' : localAd g⁻¹ (localAd g (cascadeSumVec P.p P.C)) ∈ orbitSpan x.val := by
    rwa [← hg]
  rwa [← localAd_mul,inv_mul_cancel,localAd_one] at h'

theorem Packet.active (ha : a ∈ P.C) : Active F (orbitSpan x.val) a := by
  have hea := P.cascade.sub ha
  apply (Active.neg_iff (orbit_stable x.val) hea).mp
  have h : d.weightProj (-a) (cascadeSumVec P.p P.C) ∈ orbitSpan x.val :=
    d.adSplit.proj_mem (S := orbitSpan x.val)
      (fun t _ _ ht => orbit_stable x.val t ht) P.sum_mem _
  rw [cascadeSumVec,map_sum,Finset.sum_eq_single_of_mem a ha] at h
  · rw [P.p.vectors_eq hea,d.weightProj_same (P.p.root _ hea).minus.vector_weight] at h
    exact ⟨_,h,P.spaces.minus_nonzero hea,(P.p.root _ hea).minus.vector_weight⟩
  intro i hi hne
  rw [P.p.vectors_eq (P.cascade.sub hi)]
  exact d.weightProj_other (neg_injective.ne hne.symm)
    (P.p.root _ (P.cascade.sub hi)).minus.vector_weight

theorem Packet.unique (B : Block d (orbitSpan x.val)) (hn : ¬ B.flat)
    (ha : a ∈ P.C) (hb : b ∈ P.C) (hi : B.inside a) (hj : B.inside b) : a = b := by
  by_contra hne
  have ho := (orthogonal_metric (P.cascade.sub hb) a).mp (P.cascade.orth _ ha _ hb hne)
  exact P.cascade.strong _ ha _ hb hne
    (B.signed (B.orthogonal_sum hn ⟨hi,P.active ha⟩ ⟨hj,P.active hb⟩ ho).1)

end
end PhaseTwo.Span
